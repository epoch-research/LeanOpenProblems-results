import Submission.Base

/-!
# Four-coloring by separated shells

Suppose a ball about a nonempty set `S` has a two-coloring with fewer than
`S.card` exceptional edges (this is only required at one specified radius
`shellRadius S.card`).  The same hypothesis on all subgraphs gives a proper
four-coloring.  In fact a two-coloring with defects incident to `S` can be
patched without changes outside that ball.  To patch, choose a shell with no
new defects, recurse on its interior, and alternate the two palettes there.
-/

namespace Erdos74Tools

open SimpleGraph

variable {V : Type*}

/-- With `d+1` initial defect centers, there is room for `d+1` disjoint bands
of width `shellRadius d + 1`, one of which avoids the new defect centers. -/
def shellRadius : ℕ → ℕ
  | 0 => 0
  | d + 1 => (d + 1) * (shellRadius d + 1)

private lemma le_shellRadius_succ (d : ℕ) : shellRadius d ≤ shellRadius (d+1) := by
  rw [shellRadius, Nat.succ_mul]
  omega

/-- Membership in the closed radius-`r` ball about all centers of `S`. -/
private def Near (H : SimpleGraph V) (S : Finset V) (r : ℕ) (x : V) : Prop :=
  ∃ a ∈ S, ∃ p : H.Walk x a, p.length ≤ r

private lemma near_mono {H : SimpleGraph V} {S : Finset V} {r k : ℕ} {x : V}
    (hrk : r ≤ k) (hx : Near H S r x) : Near H S k x := by
  obtain ⟨a,ha,p,hp⟩ := hx
  exact ⟨a, ha, p, hp.trans hrk⟩

private lemma near_of_mem {H : SimpleGraph V} {S : Finset V} (r : ℕ) {x : V}
    (hx : x ∈ S) : Near H S r x :=
  ⟨x, hx, .nil, Nat.zero_le _⟩

private lemma shell_gap {d : ℕ} (T : Finset V) (hT : T.card ≤ d)
    (P : ℕ → V → Prop) (hP : ∀ i x, P i x → P (i+1) x) :
    ∃ i ≤ d, ∀ x ∈ T, P (i+1) x → P i x := by
  classical
  by_contra! h
  let U (i : ℕ) := T.filter (P i)
  have hinc (i : ℕ) (hi : i ≤ d) : (U i).card < (U (i+1)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨ht,hx⟩
      exact Finset.mem_filter.mpr ⟨ht, hP i x hx⟩
    · obtain ⟨x,hx,hx',hx''⟩ := h i hi
      intro he
      have hxmem : x ∈ U (i+1) := Finset.mem_filter.mpr ⟨hx,hx'⟩
      rw [← he] at hxmem
      exact hx'' (Finset.mem_filter.mp hxmem).2
  have hlow : ∀ i ≤ d+1, i ≤ (U i).card := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hl
      have h1 := ih (by omega)
      have h2 := hinc i (by omega)
      omega
  have h1 := hlow (d+1) le_rfl
  have h2 : (U (d+1)).card ≤ T.card := Finset.card_filter_le _ _
  omega

/-- Keep just those edges with both endpoints satisfying `P`, without changing
the ambient vertex type. -/
private def crop (H : SimpleGraph V) (P : V → Prop) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ P x ∧ P y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private def paletteFlip (z : Bool × Bool) : Bool × Bool := (!z.1, z.2)

private lemma paletteFlip_injective : Function.Injective paletteFlip := by
  apply Function.LeftInverse.injective (g := paletteFlip)
  rintro ⟨b,c⟩
  simp [paletteFlip]

/-- One endpoint of each deleted edge suffices as a defect center. -/
private lemma cover_of_good (H : SimpleGraph V) (X : Finset V)
    (D : Finset (Sym2 V)) (b : V → Bool) (hb : Good H X D b) :
    ∃ T : Finset V, T.card ≤ D.card ∧
      ∀ x ∈ X, ∀ y ∈ X, H.Adj x y → x ∉ T → y ∉ T → b x ≠ b y := by
  classical
  let T := D.image (fun (e : Sym2 V) => e.out.1)
  refine ⟨T, Finset.card_image_le, ?_⟩
  intro x hx y hy ha hxt hyt
  apply hb x hx y hy ha
  intro hd
  have hmem : s(x,y).out.1 ∈ T := Finset.mem_image_of_mem _ hd
  have he : s(x,y).out.1 = x ∨ s(x,y).out.1 = y := Sym2.mem_iff.mp (Sym2.out_fst_mem _)
  exact he.elim (fun hh => hxt (hh ▸ hmem)) (fun hh => hyt (hh ▸ hmem))

/-- The radius criterion for four-colorability, phrased using walks staying
inside finite sets so that it can be applied directly from bounded witnesses. -/
theorem shellFour [Fintype V] (G : SimpleGraph V)
    (h : ∀ (H : SimpleGraph V), H ≤ G → ∀ (S X : Finset V), 0 < S.card →
      (∀ x ∈ X, ∃ a ∈ S, ∃ p : H.Walk x a,
        p.length ≤ shellRadius S.card ∧ ∀ z ∈ p.support, z ∈ X) →
      ∃ D : Finset (Sym2 V), D.card < S.card ∧ ∃ b, Good H X D b) :
    G.Colorable 4 := by
  classical
  have hball (H : SimpleGraph V) (hle : H ≤ G) (S : Finset V) (hs : 0 < S.card) :
      ∃ b : V → Bool, ∃ T : Finset V, T.card < S.card ∧
        ∀ x y, H.Adj x y → Near H S (shellRadius S.card) x →
        Near H S (shellRadius S.card) y → x ∉ T → y ∉ T → b x ≠ b y := by
    let X : Finset V := Finset.univ.filter (Near H S (shellRadius S.card))
    have hxmem (x : V) : x ∈ X ↔ Near H S (shellRadius S.card) x := by simp [X]
    obtain ⟨D,hD,b,hb⟩ := h H hle S X hs (by
      intro x hx
      obtain ⟨a,ha,p,hp⟩ := (hxmem x).mp hx
      refine ⟨a, ha, p, hp, ?_⟩
      intro z hz
      exact (hxmem z).mpr ⟨a, ha, p.dropUntil z hz, (p.length_dropUntil_le_length hz).trans hp⟩)
    obtain ⟨T,hT,hcover⟩ := cover_of_good H X D b hb
    exact ⟨b, T, hT.trans_lt hD, fun x y ha hx hy => hcover x ((hxmem x).mpr hx)
      y ((hxmem y).mpr hy) ha⟩
  have patch (d : ℕ) : ∀ (H : SimpleGraph V), H ≤ G → ∀ (S : Finset V) (b : V → Bool),
      S.card ≤ d → (∀ x y, H.Adj x y → x ∉ S → y ∉ S → b x ≠ b y) →
      ∃ c : V → Bool × Bool, (∀ x y, H.Adj x y → c x ≠ c y) ∧
        ∀ x, ¬Near H S (shellRadius d) x → c x = (false, b x) := by
    induction d with
    | zero =>
      intro H _ S b hS hb
      have hs0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst S
      refine ⟨fun x => (false,b x), ?_, fun _ _ => rfl⟩
      exact fun x y ha he => hb x y ha (by simp) (by simp) (congrArg Prod.snd he)
    | succ d ih =>
      intro H hle S b hS hb
      by_cases hsmall : S.card ≤ d
      · obtain ⟨c,hc,ho⟩ := ih H hle S b hsmall hb
        exact ⟨c, hc, fun x hn => ho x fun hne => hn (near_mono (le_shellRadius_succ _) hne)⟩
      have heq : S.card = d + 1 := by omega
      obtain ⟨b',T,hT,hgood⟩ := hball H hle S (by omega)
      rw [heq] at hT hgood
      let L := shellRadius d + 1
      obtain ⟨i,hi,hgap⟩ := shell_gap T (d := d) (by omega)
        (fun i x => Near H S (i * L) x) (fun i _ => near_mono (Nat.mul_le_mul_right L (Nat.le_succ i)))
      let r := (i+1) * L
      have hbound : r ≤ shellRadius (d+1) := Nat.mul_le_mul_right L (by omega)
      let A := Near H S r
      let H' := crop H A
      have hsub : H' ≤ H := fun _ _ ha => ha.1
      let T' := T.filter A
      have ht' : T'.card ≤ d := (Finset.card_filter_le _ _).trans (by omega)
      obtain ⟨c',hc',hout⟩ := ih H' (hsub.trans hle) T' b' ht' (by
        intro x y ha hx hy
        obtain ⟨ha',hax,hay⟩ := ha
        exact hgood x y ha' (near_mono hbound hax) (near_mono hbound hay)
          (fun htx => hx (Finset.mem_filter.mpr ⟨htx,hax⟩))
          (fun hty => hy (Finset.mem_filter.mpr ⟨hty,hay⟩)))
      have hboundary {x y : V} (ha : H.Adj x y) (hy : ¬ A y) :
          c' x = (false,b' x) := by
        apply hout
        rintro ⟨t,ht,p,hp⟩
        obtain ⟨htT,htA⟩ := Finset.mem_filter.mp ht
        obtain ⟨a,haS,w,hw⟩ := hgap t htT htA
        apply hy
        refine ⟨a, haS, .cons ha.symm ((p.mapLe hsub).append w), ?_⟩
        rw [Walk.length_cons, Walk.length_append, Walk.length_mapLe]
        dsimp [r]
        rw [Nat.succ_mul]
        dsimp [L] at *
        omega
      let c : V → Bool × Bool := fun x => if A x then paletteFlip (c' x) else (false,b x)
      refine ⟨c, ?_, ?_⟩
      · intro x y ha
        by_cases hx : A x <;> by_cases hy : A y
        · simp only [c, if_pos hx, if_pos hy]
          exact paletteFlip_injective.ne (hc' x y ⟨ha,hx,hy⟩)
        · simp [c, hx, hy, hboundary ha hy, paletteFlip]
        · simp [c, hx, hy, hboundary ha.symm hx, paletteFlip]
        · simp only [c, if_neg hx, if_neg hy]
          intro hf
          exact hb x y ha (fun hh => hx (near_of_mem r hh)) (fun hh => hy (near_of_mem r hh))
            (congrArg Prod.snd hf)
      · intro x hx
        exact if_neg (show ¬ A x from fun hax => hx (near_mono hbound hax))
  obtain ⟨c,hc,-⟩ := patch (Finset.univ : Finset V).card G le_rfl Finset.univ
    (fun _ => false) le_rfl (fun x _ _ hx => False.elim (hx (Finset.mem_univ x)))
  let col : G.Coloring (Bool × Bool) := Coloring.mk c (fun {x y} => hc x y)
  simpa using col.colorable

end Erdos74Tools
