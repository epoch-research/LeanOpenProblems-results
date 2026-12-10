import Submission.Chain.GuardsSelect

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Negligibility of interval guards (§3)

`intGuard_negl` works in the *same* bounded sequence in which the typed
power of the ambient chain is eventually absent. The only inductions it
uses are typed `Force` for the nonempty complementary chains. The wrapper
`intGuards_negl_of_ref` puts the force hypotheses on the original sequence.
Neither short-path negligibility nor a strip exponent is required here. -/
namespace SC
open Finset Filter TreeCount
open scoped Classical
noncomputable section
namespace Guards

/-- Failures of a single predetermined typicality test, counted in whole rows. -/
def failures (Q : Form) (F : Flank) (H : Host) (o : Bool) (d L r w : ℕ) :=
  (rows Q H o).filter fun f ↦ ¬ F.Test H o d L r w f

theorem failures_small {W : World} {G : Seq} {Q : Form} {F : Flank} {o : Bool}
    (bounded : W.Bounded G) (tree : Q.Tree) (law : F.Law Q) (force : F.on=true → W.Force G F.P o)
    (L r w C : ℕ) : ∀ᶠ i in W.u.toFilter,
    C*(failures Q F (G i) o (W.d i) L r w).card < W.n i * W.d i^Q.edges.card := by
  by_cases on : F.on=true
  · have hp := law.root on; have hs := mem_sdiff.mp (law.socket on)
    have pinne : F.pin≠F.sock := fun e ↦ hs.2 (e ▸ hp)
    have pin := typical_pin (force on) hp (law.valid.1 hp) (law.edge on)
      (fun x hx ↦ incident_of_conn (law.conn on) (law.valid.1 hp) hs.1 pinne hx) L r w (C*W.K^Q.edges.card)
    filter_upwards [pin,bounded,W.d_top.eventually_ge_atTop 1] with i small deg hd
    let H := G i
    let d := W.d i
    let A := failures Q F H o d L r w
    let B := badPins F.P H o d L r w F.pin F.sock
    have par := (mem_sdiff.mp (law.parent on)).1
    have sub (f) (hf : f∈A) : f F.par∈B := by
      obtain ⟨hr,bad⟩ := mem_filter.mp hf
      obtain ⟨hv,side⟩ := (row_fits hr).2.1 _ par
      refine mem_filter.mpr ⟨hv,side.trans (congrArg (xor · o) (law.color on)),fun h ↦ bad (fun _ ↦ h)⟩
    have cap := fiber_upper A (fun f ↦ f F.par) B sub (m:=(W.K*d)^Q.edges.card) (by
      intro y _; exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (tree_support_bound (o:=o) tree deg.2 par y))
    calc C*A.card ≤ C*(B.card*(W.K*d)^Q.edges.card) := Nat.mul_le_mul_left _ cap
         _ = (C*W.K^Q.edges.card*B.card)*d^Q.edges.card := by rw [mul_pow]; ring
         _ < _ := Nat.mul_lt_mul_of_pos_right small (pow_pos hd _)
  · filter_upwards [W.npos,W.d_top.eventually_ge_atTop 1] with i hn hd
    have e : failures Q F (G i) o (W.d i) L r w = ∅ := filter_eq_empty_iff.mpr (fun f _ h ↦ h (fun j ↦ (on j).elim))
    rw [e,card_empty,mul_zero]; exact Nat.mul_pos hn (pow_pos hd _)

/-- Abstract finite-role transfer. Typicality thresholds are fixed from `C`
*before* passing to an eventual set. Failure of the final occurrence leaves
less than `1/C` of the mass already at `budget Q L R b`. -/
theorem layout_negl {W : World} {G : Seq} {T Q : Form} {L R : Flank} {o b}
    (bounded : W.Bounded G) (lay : Layout T Q L R) (tree : Q.Tree)
    (leaf : ∀ x∈Q.roots, ∃ y∈Q.inner, ∀ z, Q.Join x z ↔ z=y) (ne : Q.inner.Nonempty)
    (left : L.on=true → W.Force G L.P o) (right : R.on=true → W.Force G R.P o)
    (absent : ∀ᶠ i in W.u.toFilter, ¬ Occurs T (G i) o b) : W.Negl G Q o := by
  intro C
  let M := budget Q L R b
  let K := W.K+1
  let prodC := (2*C)*K^(Q.inner.card-1)*K^(tips Q L R).card
  let c := 2*(K+1)*prodC
  obtain ⟨r,t,thin⟩ := Wedge.thin K c b
  let w₁ := firstBudget Q L R
  let w₂ := secondBudget Q L R b
  have smallL := failures_small bounded tree lay.left left (c*K) r w₁ (4*C)
  have smallR := failures_small bounded tree lay.right right t b w₂ (4*C)
  refine ⟨M,?_⟩
  filter_upwards [bounded,absent,W.npos,W.d_top.eventually_ge_atTop 1,smallL,smallR] with i deg no hn hd sl sr
  let H := G i
  let d := W.d i
  let A := amps Q H o M
  let badL := failures Q L H o d (c*K) r w₁
  let badR := failures Q R H o d t b w₂
  let ok := A.filter fun f ↦ L.Test H o d (c*K) r w₁ f ∧ R.Test H o d t b w₂ f
  by_contra! mass
  have co : A⊆ok ∪ badL ∪ badR := by
    intro f hf
    by_cases h : L.Test H o d (c*K) r w₁ f
    · by_cases j : R.Test H o d t b w₂ f
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hf,h,j⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hf).1,j⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hf).1,h⟩))
  have hc := (card_le_card co).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have go : W.n i*d^Q.edges.card ≤ 2*C*ok.card := by
    change W.n i*d^Q.edges.card ≤ C*A.card at mass
    change 4*C*badL.card < W.n i*d^Q.edges.card at sl
    change 4*C*badR.card < W.n i*d^Q.edges.card at sr
    nlinarith only [Nat.mul_le_mul_left 4 mass,Nat.mul_le_mul_left (4*C) hc,sl,sr]
  have hD (x) : (H.nb x).card ≤ K*d := (deg.2 x).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  obtain ⟨g,hg,⟨relation⟩⟩ := dense_sockets lay tree leaf ne hn hd deg.1 hD (F:=ok) (M:=M) (filter_subset ..) go
  obtain ⟨ga,gl,gr⟩ := mem_filter.mp hg
  exact no (sockets_force lay tree.1 hd (Nat.succ_pos _) hD (row_fits (mem_filter.mp ga).1) relation thin gl gr)

end Guards
open Guards

/-- A guard in an absent orientation is negligible at that very orientation.
Each complement needs force only when it is nonempty; in particular `J=I`
requires neither induction hypothesis. -/
theorem intGuard_negl {W : World} {G : Seq} {k a b l h t : ℕ} {m : ℕ → ℕ} {o : Bool}
    (hk : 2≤k) (w : Within a b l h) (bounded : W.Bounded G)
    (absent : ∀ᶠ i in W.u.toFilter, ¬ Occurs (chain k m a b) (G i) o t)
    (left : a<l → W.Force G (chain k m a (l-a)) o)
    (right : l+h<a+b → W.Force G (chain k m (l+h) (a+b-(l+h))) o) :
    W.Negl G (intGuard k m a b l h) o := by
  apply layout_negl bounded (interval_layout hk w) (intGuard_tree hk w)
    (fun _ hx ↦ guard_root_leaf hk w.2.1 w.left_pos hx) _ (fun u ↦ left (of_decide_eq_true u))
    (fun u ↦ right (of_decide_eq_true u)) absent
  exact ⟨site l,(site_mem_guard_inner_iff (by omega) w.2.1 w.left_pos).mpr (mem_roleSites.mpr (by have := w.2.1; omega))⟩

/-- Interval-induction interface: the force hypotheses live on the ambient
sequence. The conclusion holds simultaneously for all guards in the *given*
absent refinement, without thinning separately for different intervals. -/
theorem intGuards_negl_of_ref {W : World} {G H : Seq} {k a b t : ℕ} {m : ℕ → ℕ} {o : Bool}
    (hk : 2≤k) (bounded : W.Bounded G) (ref : W.Ref H G)
    (smaller : ∀ s q, Within a b s q → q<b → W.Force G (chain k m s q) o)
    (absent : ∀ᶠ i in W.u.toFilter, ¬ Occurs (chain k m a b) (H i) o t) :
    ∀ l h, Within a b l h → W.Negl H (intGuard k m a b l h) o := by
  intro l h w; obtain ⟨wa,wh,wb⟩ := w
  apply intGuard_negl hk ⟨wa,wh,wb⟩ (Long.bounded_sub bounded ref) absent
  · intro on J sub; exact smaller a (l-a) (by unfold Within; omega) (by omega) J (Long.ref_trans sub ref)
  · intro on J sub; exact smaller (l+h) (a+b-(l+h)) (by unfold Within; omega) (by omega) J (Long.ref_trans sub ref)

/-- If typed force fails, one and the same dense refinement witnesses absence
and negligibility of every interval guard. -/
theorem exists_ref_intGuards_negl {W : World} {G : Seq} {k a b : ℕ} {m : ℕ → ℕ} {o : Bool}
    (hk : 2≤k) (bounded : W.Bounded G)
    (smaller : ∀ s q, Within a b s q → q<b → W.Force G (chain k m s q) o)
    (failure : ¬ W.Force G (chain k m a b) o) :
    ∃ H, W.Ref H G ∧ (∃ t, ∀ᶠ i in W.u.toFilter, ¬ Occurs (chain k m a b) (H i) o t) ∧
      ∀ l h, Within a b l h → W.Negl H (intGuard k m a b l h) o := by
  unfold World.Force at failure; push Not at failure
  obtain ⟨H,ref,t,fail⟩ := failure
  exact ⟨H,ref,⟨t,fail⟩,intGuards_negl_of_ref hk bounded ref smaller fail⟩

end
end SC
