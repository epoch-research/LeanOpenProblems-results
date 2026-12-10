import Submission.D713RoutePools

/-! Common supply, reverse blocking, and composition of constant-output fans. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Route
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V Z : Type*} {G : SimpleGraph V} {l : Labels V Z} {g A N D : ℝ} {h r q : ℕ}

/-- Ordered router tuple selected by double counting; no size assumption on `h`. -/
theorem common (B X : Finset V) (hX : X.Nonempty) (U : V → Fin h → Finset V) {b : ℝ}
    (hb : 0 ≤ b) (sub : ∀ t ∈ B, ∀ i, U t i ⊆ X) (size : ∀ t ∈ B, ∀ i, b ≤ (U t i).card) :
    ∃ z : Fin h → V, (∀ i, z i ∈ X) ∧
      B.card*b^h ≤ (X.card:ℝ)^h*(B.filter (fun t ↦ ∀ i, z i ∈ U t i)).card := by
  let P := Fintype.piFinset fun _ : Fin h ↦ X
  let rel (t : V) (z : Fin h → V) := ∀ i, z i ∈ U t i
  have ne : P.Nonempty := ⟨fun _ ↦ hX.choose,Fintype.mem_piFinset.mpr fun _ ↦ hX.choose_spec⟩
  obtain ⟨z,hz,hm⟩ := P.exists_max_image (fun z ↦ (B.filter (fun t ↦ rel t z)).card) ne
  refine ⟨z,Fintype.mem_piFinset.mp hz,?_⟩
  have rows t (ht : t ∈ B) : b^h ≤ (P.bipartiteAbove rel t).card := by
    have eqn : P.bipartiteAbove rel t = Fintype.piFinset (U t) := by
      ext a; simp only [P,rel,mem_bipartiteAbove,Fintype.mem_piFinset]; exact ⟨And.right,fun ha ↦ ⟨fun i ↦ sub t ht i (ha i),ha⟩⟩
    rw [eqn,Fintype.card_piFinset,Nat.cast_prod]; simpa using prod_le_prod (s := (univ : Finset (Fin h))) (fun _ _ ↦ hb) (fun i _ ↦ size t ht i)
  have e := B.card_nsmul_le_card_nsmul rel rows (fun z' hz' ↦ (Nat.cast_le (α := ℝ)).mpr (hm z' hz')) (t := P)
  simpa [P,rel,nsmul_eq_mul] using e

def revAt {x} (y : V) (p : Leg G x) : Leg G y := if e : p.1 = y then ⟨x,(p.2.copy rfl e).reverse⟩ else ⟨y,.nil⟩

/-- A fixed router loses only `r |S| (q+1) N/(aD)` heavy destinations. -/
theorem blocked (C : Core G g A N D) (H : Local (G := G) l C.live q) (B : Finset V) (hB : B ⊆ C.live)
    (z : V) (hz : z ∈ C.live) (s : (t : V) → Finset (Leg G t))
    (sub : ∀ t ∈ B, s t ⊆ pool G C.live r t) {a : ℝ}
    (heavy : ∀ t ∈ B, a*D^r/N ≤ ((s t).filter (fun p ↦ p.1 = z)).card)
    (S : Finset (V ⊕ Z)) :
    let bad := B.filter (fun t ↦ ¬ ∃ p : G.Walk t z, ⟨z,p⟩ ∈ s t ∧ Disjoint (foot l p.reverse) S)
    (bad.card:ℝ)*a*D ≤ (r*S.card*(q+1):ℕ)*N := by
  intro bad; let hit := (pool G C.live r z).filter (fun p ↦ ¬ Disjoint (foot l p.2) S)
  have row t (ht : t ∈ bad) : a*D^r/N ≤ (hit.filter (fun p ↦ p.1 = t)).card := by
    obtain ⟨hb,hn⟩ := mem_filter.mp ht
    apply (heavy t hb).trans; apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (revAt z)
    · rintro ⟨y,p⟩ hp; obtain ⟨hs,e⟩ := mem_filter.mp hp; change y=z at e; subst y
      obtain ⟨hl,hv⟩ := (mem_pool (hB hb) r).mp (sub t hb hs)
      have hm : (⟨t,p.reverse⟩ : Leg G z) ∈ pool G C.live r z := (mem_pool hz _).mpr ⟨by simpa using hl,by simpa using hv⟩
      exact (show revAt z ⟨z,p⟩ = ⟨t,p.reverse⟩ by simp [revAt]) ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨hm,fun hh ↦ hn ⟨p,hs,hh⟩⟩,rfl⟩
    · rintro ⟨y,p⟩ hp ⟨y',p'⟩ hp' e; obtain rfl : y=z := (mem_filter.mp hp).2; obtain rfl : y'=y := (mem_filter.mp hp').2
      have e' : p.reverse = p'.reverse := by simpa [revAt] using e
      simp [show p = p' by simpa using congrArg Walk.reverse e']
  have e := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter hit bad Sigma.fst] at e
  have e' := e.trans ((Nat.cast_le (α := ℝ)).mpr (card_filter_le ..))
  have rev := C.hit_bound l H S r hz; simp only [Core.avg,sum_boole] at rev
  have hd := C.Dpos; have hn := C.Npos
  change (hit.card:ℝ)/D^r ≤ _ at rev
  rw [div_le_div_iff₀ (pow_pos hd r) hd] at rev
  apply le_of_mul_le_mul_right _ (pow_pos hd r)
  have h₁ := (div_le_iff₀ hn).mp (show bad.card*a*D^r/N ≤ hit.card by rw [show bad.card*a*D^r/N = bad.card*(a*D^r/N) by ring]; exact e')
  push_cast at *; nlinarith only [mul_le_mul_of_nonneg_right h₁ hd.le,mul_le_mul_of_nonneg_right rev hn.le]

structure Fan (G : SimpleGraph V) (l : Labels V Z) (r : ℕ) {h : ℕ} (z : Fin h → V) where
  t : V
  p : ∀ i, G.Walk t (z i)
  len : ∀ i, (p i).length = r
  valid : ∀ i, Valid l (p i)
  sep : ∀ i j, i ≠ j → Disjoint (foot l (p i)) (foot l (p j))

def Fan.used {z : Fin h → V} (F : Fan G l r z) := univ.biUnion (fun i ↦ foot l (F.p i).reverse)

/-- `sep` in each fan allows just the terminal to be shared; `across` allows
just the routers between fans. The footprints include edge labels. -/
structure Grid (G : SimpleGraph V) (l : Labels V Z) (B : Finset V) (r h m : ℕ) where
  router : Fin h → V
  fan : Fin m → Fan G l r router
  terminal : ∀ j, (fan j).t ∈ B
  across : ∀ j k, j ≠ k → Disjoint (fan j).used (fan k).used

theorem grow_grid {z : Fin h → V} (B : Finset V) (m k : ℕ)
    (next : ∀ S : Finset (V ⊕ Z), S.card ≤ m*k → ∃ F : Fan G l r z, F.t ∈ B ∧ F.used.card ≤ k ∧ Disjoint F.used S) :
    Nonempty (Grid G l B r h m) := by
  have aux (n : ℕ) (hn : n ≤ m) : ∃ f : Fin n → Fan G l r z, (∀ i, (f i).t ∈ B ∧ (f i).used.card ≤ k) ∧
      ∀ i j, i ≠ j → Disjoint (f i).used (f j).used := by
    induction n with
    | zero => exact ⟨Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
    | succ n ih =>
      obtain ⟨f,hf,hsep⟩ := ih (by omega)
      let S := univ.biUnion (fun i ↦ (f i).used)
      have hs : S.card ≤ m*k := (card_biUnion_le_card_mul (univ : Finset (Fin n)) (fun i ↦ (f i).used) k (fun i _ ↦ (hf i).2)).trans (by simp; gcongr; omega)
      obtain ⟨F,ht,hk,hd⟩ := next S hs
      refine ⟨Fin.cons F f,Fin.forall_fin_succ.mpr ⟨⟨ht,hk⟩,hf⟩,?_⟩
      intro i j hij; cases i using Fin.cases <;> cases j using Fin.cases
      · contradiction
      · exact hd.mono_right (subset_biUnion_of_mem (fun i ↦ (f i).used) (mem_univ _))
      · exact (hd.mono_right (subset_biUnion_of_mem (fun i ↦ (f i).used) (mem_univ _))).symm
      · exact hsep _ _ (fun he ↦ hij (congrArg Fin.succ he))
  obtain ⟨f,hf,hs⟩ := aux m le_rfl; exact ⟨⟨z,f,fun j ↦ (hf j).1,hs⟩⟩
end
end D713.Route
