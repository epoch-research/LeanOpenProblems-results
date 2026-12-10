import Submission.Core
import Submission.ThinBasic

/-!
# Grid-free reserves by finite edge coloring

Color the edges, then let each vertex select its most frequent incident color. The degree
bound holds for *every* coloring. For two enumerated sides of a grid, guess also the
selected colors at their vertices: this gives only `(v*k)^(2*h)` configurations. For
one configuration each of its `h*h` distinct cells permits at most two of the `k`
colors. The strict counting inequality below therefore suffices to avoid all grids.
-/

namespace EG

/-- The edge set contains no complete grid on two sets of `h` distinct vertices.
For loopless edge sets the two shores of any complete grid are automatically disjoint. -/
def GridFree (h : ℕ) (E : ES) : Prop :=
  ∀ L R : VS, L.card = h → R.card = h → ¬ (∀ x ∈ L, ∀ y ∈ R, s(x,y) ∈ E)

lemma GridFree.mono {h : ℕ} {E J : ES} (hg : GridFree h E) (hj : J ⊆ E) : GridFree h J :=
  fun L R hL hR hall ↦ hg L R hL hR fun x hx y hy ↦ hj (hall x hx y hy)

namespace Reserve

open Classical in
/-- Count a cylinder of colorings by multiplying numbers of permitted colors.
Written without division, this remains valid when the full domain is empty. -/
private lemma cylinder {D T : Type*} [Fintype D] [Fintype T] {k : ℕ}
    (f : T → D) (hf : Function.Injective f) (a : T → Finset (Fin k))
    (ha : ∀ i, (a i).card ≤ 2) :
    (Finset.univ.filter (fun c : D → Fin k ↦ ∀ i, c (f i) ∈ a i)).card * k^(Fintype.card T) ≤
      k^(Fintype.card D) * 2^(Fintype.card T) := by
  classical
  let U := Finset.univ.image f
  have hu : U.card = Fintype.card T := by simp [U, Finset.card_image_of_injective _ hf]
  let B (e : D) : Finset (Fin k) := if h : ∃ i, f i = e then a h.choose else Finset.univ
  have hB (i : T) : B (f i) = a i := by
    have hi : ∃ j, f j = f i := ⟨i, rfl⟩
    simp only [B, dif_pos hi, hf hi.choose_spec]
  have hout (e : D) (he : e ∈ Uᶜ) : B e = Finset.univ := by
    have hh : ¬∃ i, f i = e := by simpa [U] using he
    simp [B, hh]
  have sub : (Finset.univ.filter (fun c : D → Fin k ↦ ∀ i, c (f i) ∈ a i)) ⊆
      Fintype.piFinset B := by
    intro c hc; apply Fintype.mem_piFinset.mpr; intro e
    by_cases he : e ∈ U
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact hB i ▸ (Finset.mem_filter.mp hc).2 i
    · simp [hout e (Finset.mem_compl.mpr he)]
  have hprod : (Fintype.piFinset B).card ≤ k^Uᶜ.card * 2^U.card := by
    rw [Fintype.card_piFinset, ← Finset.prod_compl_mul_prod U]
    apply Nat.mul_le_mul
    · rw [← Finset.prod_const]; apply le_of_eq; apply Finset.prod_congr rfl
      intro e he; simp [hout e he]
    · rw [← Finset.prod_const]; apply Finset.prod_le_prod'; intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; rw [hB]; exact ha i
  calc _ ≤ (k^Uᶜ.card * 2^U.card) * k^(Fintype.card T) :=
             Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans hprod)
       _ = k^(Uᶜ.card + U.card) * 2^U.card := by rw [← hu, pow_add]; ac_rfl
       _ = _ := by rw [Finset.card_compl_add_card, hu]

/-- A strict union bound over the finite pattern space, by cardinal arithmetic alone. -/
private lemma avoid {P D T : Type*} [Fintype P] [Fintype D] [Fintype T] {k : ℕ}
    (hk : 0 < k) (f : P → T → D) (a : P → T → Finset (Fin k))
    (ha : ∀ p i, (a p i).card ≤ 2)
    (budget : Fintype.card P * 2^(Fintype.card T) < k^(Fintype.card T)) :
    ∃ c : D → Fin k, ∀ p, Function.Injective (f p) → ¬∀ i, c (f p i) ∈ a p i := by
  classical
  let bad (p : P) := Finset.univ.filter fun c : D → Fin k ↦
    Function.Injective (f p) ∧ ∀ i, c (f p i) ∈ a p i
  have hb (p : P) : (bad p).card * k^(Fintype.card T) ≤ k^(Fintype.card D)*2^(Fintype.card T) := by
    by_cases hf : Function.Injective (f p)
    · simpa [bad, hf] using cylinder (f p) hf (a p) (ha p)
    · simp [bad, hf]
  let allBad := Finset.univ.biUnion bad
  have hcount : allBad.card * k^(Fintype.card T) ≤
      k^(Fintype.card D) * (Fintype.card P * 2^(Fintype.card T)) := calc
    _ ≤ (∑ p, (bad p).card) * k^(Fintype.card T) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = _ := Finset.sum_mul ..
    _ ≤ ∑ _p : P, k^(Fintype.card D)*2^(Fintype.card T) := Finset.sum_le_sum fun p _ ↦ hb p
    _ = _ := by simp [mul_left_comm]
  have hlt := hcount.trans_lt (Nat.mul_lt_mul_of_pos_left budget (pow_pos hk _))
  have hsmall : allBad.card < (Finset.univ : Finset (D → Fin k)).card := by
    simpa using Nat.lt_of_mul_lt_mul_right hlt
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  exact ⟨c, fun p hf h ↦ hc (Finset.mem_biUnion.mpr ⟨p, by simp, Finset.mem_filter.mpr ⟨by simp, hf, h⟩⟩)⟩

private lemma gridColor (S : VS) {k h : ℕ} (hk : 0 < k)
    (budget : (S.card * k)^(2*h) * 2^(h*h) < k^(h*h)) :
    ∃ c : Sym2 ℕ → Fin k, ∀ (l r : Fin h → S) (a b : Fin h → Fin k),
      Function.Injective (fun ij : Fin h × Fin h ↦ s((l ij.1 : ℕ),(r ij.2 : ℕ))) →
      ¬ ∀ i j, c s((l i : ℕ),(r j : ℕ)) ∈ ({a i, b j} : Finset (Fin k)) := by
  classical
  let P := (Fin h → S × Fin k) × (Fin h → S × Fin k)
  let f (p : P) (ij : Fin h × Fin h) : S.sym2 :=
    ⟨s(((p.1 ij.1).1 : ℕ), ((p.2 ij.2).1 : ℕ)),
      Finset.mk_mem_sym2_iff.mpr ⟨(p.1 ij.1).1.2, (p.2 ij.2).1.2⟩⟩
  let a (p : P) (ij : Fin h × Fin h) : Finset (Fin k) := {(p.1 ij.1).2, (p.2 ij.2).2}
  obtain ⟨col, hc⟩ := avoid hk f a (by intro p ij; exact (Finset.card_insert_le ..).trans (by simp))
    (by simpa only [P, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
                    two_mul, pow_add] using budget)
  let c (e : Sym2 ℕ) := if he : e ∈ S.sym2 then col ⟨e,he⟩ else ⟨0,hk⟩
  refine ⟨c, ?_⟩
  intro l r u v hin hall
  let p : P := (fun i ↦ (l i,u i), fun j ↦ (r j,v j))
  apply hc p (fun _ _ he ↦ hin (congrArg Subtype.val he))
  intro ij
  simpa [c, f, a, p, Finset.mk_mem_sym2_iff] using hall ij.1 ij.2

/-- Integral version of the reserve selection, with the precise finite counting test.
Every vertex retains at least a `1/k` fraction of its incident edges. -/
theorem select {S : VS} {E : ES} {h k : ℕ} (hv : Valid S E) (hh : 0 < h) (hk : 0 < k)
    (budget : (S.card * k)^(2*h) * 2^(h*h) < k^(h*h)) :
    ∃ R ⊆ E, GridFree h R ∧ ∀ x, deg E x ≤ k * deg R x := by
  classical
  obtain ⟨col, avoids⟩ := gridColor S hk budget
  let star (x : ℕ) := E.filter (x ∈ ·)
  let cnt (x : ℕ) (a : Fin k) := ((star x).filter fun e ↦ col e = a).card
  have best (x : ℕ) : ∃ a : Fin k, (star x).card ≤ k * cnt x a := by
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩, by simp⟩
    obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (cnt x) hne
    refine ⟨a, ?_⟩
    calc (star x).card = ∑ j, cnt x j := Finset.card_eq_sum_card_fiberwise (fun e _ ↦ Finset.mem_univ (col e))
         _ ≤ ∑ _j : Fin k, cnt x a := Finset.sum_le_sum ha
         _ = _ := by simp
  choose label hl using best
  let R := E.filter fun e ↦ ∃ x ∈ e, col e = label x
  have hRE : R ⊆ E := Finset.filter_subset ..
  refine ⟨R, hRE, ?_, ?_⟩
  · intro L B hL hB hall
    let u := (L.equivFinOfCardEq hL).symm
    let v := (B.equivFinOfCardEq hB).symm
    let i₀ : Fin h := ⟨0, hh⟩
    have hLS : L ⊆ S := fun x hx ↦ Thin.ends hv (hRE (hall x hx (v i₀) (v i₀).2)) (by simp)
    have hBS : B ⊆ S := fun y hy ↦ Thin.ends hv (hRE (hall (u i₀) (u i₀).2 y hy)) (by simp)
    let l (i : Fin h) : S := ⟨u i,hLS (u i).2⟩
    let r (j : Fin h) : S := ⟨v j,hBS (v j).2⟩
    have hlr (i j : Fin h) : (l i : ℕ) ≠ (r j : ℕ) := by
      intro he
      exact hv.2 _ (hRE (hall (u i) (u i).2 (v j) (v j).2)) (Sym2.mk_isDiag_iff.mpr he)
    apply avoids l r (fun i ↦ label (l i)) (fun j ↦ label (r j))
    · intro ij pq he
      rcases (Sym2.eq_iff.mp he) with h | h
      · exact Prod.ext (u.injective (Subtype.ext h.1)) (v.injective (Subtype.ext h.2))
      · exact (hlr ij.1 pq.2 h.1).elim
    · intro i j
      obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp (hall (u i) (u i).2 (v j) (v j).2)).2
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> simp [he, l, r]
  · intro x
    apply (hl x).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro e he
    obtain ⟨hes, hcol⟩ := Finset.mem_filter.mp he
    obtain ⟨heE, hxe⟩ := Finset.mem_filter.mp hes
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heE, x, hxe, hcol⟩, hxe⟩

end Reserve
end EG
