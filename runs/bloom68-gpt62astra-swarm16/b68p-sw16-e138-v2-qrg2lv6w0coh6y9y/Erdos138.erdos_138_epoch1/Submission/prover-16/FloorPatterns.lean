import FormalConjecturesUtil

/-! A polynomial bound on sampled two-parameter floor vectors. -/
namespace Erdos138.FloorPatterns
private def cut {ι : Type*} (s : ι → ℝ) : Option ι → Set ι
  | none => ∅
  | some j => {i | s i ≤ s j}

private lemma cut_encode {ι : Type*} [Fintype ι] (s : ι → ℝ) (x : ℝ) :
    ∃ o : Option ι, ∀ i, s i ≤ x ↔ i ∈ cut s o := by
  classical
  let L := Finset.univ.filter (fun i => s i ≤ x)
  by_cases h : L.Nonempty
  · obtain ⟨j,hj,hm⟩ := L.exists_max_image s h
    use some j
    exact fun i => ⟨fun hi => hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),
      fun hi => hi.trans (Finset.mem_filter.mp hj).2⟩
  · use none
    intro i
    constructor
    · exact fun hi => (h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim
    · simp [cut]

private noncomputable def cross {ι : Type*} (v b : ι → ℝ) (j i : ι) : ℝ :=
  (b j-b i)/(v i-v j)

private noncomputable def lineDecode {ι : Type*} (v b : ι → ℝ)
    (s : Option ι × Option ι × Option ι) : Set ι :=
  match s.1 with
  | none => ∅
  | some j => {i | if v i < v j then i ∈ cut (cross v b j) s.2.1
      else if v j < v i then i ∈ cut (fun i => -cross v b j i) s.2.2 else b i ≤ b j}

private theorem lines_encoded {ι : Type*} [Fintype ι] (v b : ι → ℝ) (x y : ℝ) :
    ∃ s, {i | b i + v i*y ≤ x} = lineDecode v b s := by
  classical
  obtain ⟨o,ho⟩ := cut_encode (fun i => b i + v i*y) x
  cases o with
  | none =>
    exact ⟨(none,none,none), Set.ext fun i => ho i⟩
  | some j =>
    obtain ⟨l,hl⟩ := cut_encode (cross v b j) y
    obtain ⟨r,hr⟩ := cut_encode (fun i => -cross v b j i) (-y)
    use (some j,l,r)
    ext i
    change b i + v i*y ≤ x ↔ _
    rw [ho]
    change (b i + v i*y ≤ b j + v j*y) ↔ (if v i < v j then _ else if v j < v i then _ else _)
    split_ifs with h h
    · rw [← hl, cross, div_le_iff_of_neg (sub_neg.mpr h)]
      constructor <;> intro H <;> nlinarith
    · rw [← hr, neg_le_neg_iff, cross, le_div_iff₀ (sub_pos.mpr h)]
      constructor <;> intro H <;> nlinarith
    · have he : v i = v j := by linarith
      simp [he]

theorem line_cover {ι : Type*} [Fintype ι] (v b : ι → ℝ) :
    ∃ F : Finset (Set ι), F.card ≤ (Fintype.card ι + 1)^3 ∧
      ∀ x y : ℝ, {i | b i + v i*y ≤ x} ∈ F := by
  classical
  use Finset.univ.image (lineDecode v b)
  constructor
  · exact Finset.card_image_le.trans_eq (by simp [pow_succ, mul_comm])
  · intro x y
    obtain ⟨s,hs⟩ := lines_encoded v b x y
    exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,hs.symm⟩

private lemma count_fin_lt (m n : ℕ) (h : m ≤ n) :
    (Finset.univ.filter (fun j : Fin n => j.val < m)).card = m := by
  classical
  let K := Finset.univ.filter (fun j : Fin n => j.val < m)
  have he : K.image Fin.val = Finset.range m := by
    ext j
    simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx
    · exact fun hj => ⟨⟨j,hj.trans_le h⟩, hj,rfl⟩
  rw [← Finset.card_image_of_injective K Fin.val_injective, he, Finset.card_range]

theorem floor_cover {ι : Type*} [Fintype ι] (v c : ι → ℝ) (lo : ι → ℤ) (R : ℕ) :
    ∃ F : Finset (ι → ℤ), F.card ≤ (Fintype.card ι * R + 1)^3 ∧
      ∀ x y : ℝ, (∀ i, lo i ≤ ⌊c i + x + v i*y⌋ ∧ ⌊c i + x + v i*y⌋ ≤ lo i + R) →
        (fun i => ⌊c i + x + v i*y⌋) ∈ F := by
  classical
  let B (t : ι × Fin R) : ℝ := lo t.1 + (t.2.val : ℝ) + 1 - c t.1
  let V (t : ι × Fin R) : ℝ := -v t.1
  obtain ⟨H,hcard,hH⟩ := line_cover V B
  let decode (P : Set (ι × Fin R)) (i : ι) : ℤ :=
    lo i + ((Finset.univ.filter (fun j : Fin R => (i,j) ∈ P)).card : ℤ)
  use H.image decode
  constructor
  · exact Finset.card_image_le.trans (by simpa using hcard)
  · intro x y hb
    apply Finset.mem_image.mpr
    refine ⟨{t | B t + V t * y ≤ x}, hH x y, ?_⟩
    funext i
    let z : ℤ := ⌊c i + x + v i*y⌋
    have hz := hb i
    change lo i ≤ z ∧ z ≤ lo i + R at hz
    have hm : (z-lo i).toNat ≤ R := by omega
    have hfil : ∀ j : Fin R, B (i,j) + V (i,j)*y ≤ x ↔ j.val < (z-lo i).toNat := by
      intro j
      have H : B (i,j) + V (i,j)*y ≤ x ↔ ((lo i + j.val + 1 : ℤ) : ℝ) ≤ c i+x+v i*y := by
        dsimp [B,V]; push_cast; constructor <;> intro H <;> linarith
      rw [H, ← Int.le_floor]
      change lo i + j.val + 1 ≤ z ↔ _
      omega
    change lo i + ((Finset.univ.filter (fun j : Fin R => B (i,j)+V (i,j)*y ≤ x)).card : ℤ) = z
    simp_rw [hfil]
    rw [count_fin_lt _ _ hm]
    omega
end Erdos138.FloorPatterns
