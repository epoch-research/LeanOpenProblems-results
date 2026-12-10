import Submission.Frame
/-! The explicit four-group finite palette and sparse radix estimates for Erdős 97. -/
namespace E97.PaletteConstruction
noncomputable section
private def dig (n : ℕ) : ℝ := 100 ^ n
private def xs (s : Finset ℕ) : ℝ := ∑ n ∈ s, dig n
private def hs (s : Finset ℕ) : ℝ := ∑ n ∈ s, (dig n)^2
private lemma dig_pos (n : ℕ) : 0 < dig n := by unfold dig; positivity

private lemma tailBound {s : Finset ℕ} {k : ℕ} (card : s.card ≤ 4)
    (h : ∀ n ∈ s, n < k) : xs s ≤ 4 * dig k / 100 ∧ hs s ≤ 4 * (dig k)^2 / 100 := by
  have hf (n : ℕ) (hn : n ∈ s) : 100 * dig n ≤ dig k := by
    rw [dig, mul_comm, ← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (h n hn)
  have cardR : (s.card : ℝ) ≤ 4 := by exact_mod_cast card
  have bound (f : ℕ → ℝ) (v : ℝ) (hv : 0 ≤ v) (hf : ∀ n ∈ s, f n ≤ v / 100) :
      ∑ n ∈ s, f n ≤ 4 * v / 100 := by
    calc ∑ n ∈ s, f n ≤ ∑ _n ∈ s, v / 100 := Finset.sum_le_sum hf
         _ = (s.card : ℝ) * (v / 100) := by simp
         _ ≤ 4 * (v / 100) := by gcongr
         _ = _ := by ring
  constructor
  · exact bound dig _ (dig_pos k).le fun n hn => by linarith [hf n hn]
  · apply bound _ _ (sq_nonneg _)
    intro n hn
    have hh := (sq_le_sq₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) (dig_pos n).le) (dig_pos k).le).2 (hf n hn)
    nlinarith [sq_nonneg (dig n)]

private lemma dominant {L R : Finset ℕ} {k : ℕ} (lcard : L.card ≤ 4) (rcard : R.card ≤ 4)
    (hk : k ∈ L) (hL : ∀ n ∈ L, n ≤ k) (hR : ∀ n ∈ R, n < k) :
    hs R < hs L ∧ |hs L - hs R| < 2 * (xs L - xs R)^2 := by
  have h1 := tailBound rcard hR
  have h2 := tailBound (s := L.erase k) (k := k) (Finset.card_erase_le.trans lcard) (by
    intro n hn; obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hn; exact lt_of_le_of_ne (hL n hh) hne)
  have hx : dig k ≤ xs L := Finset.single_le_sum (fun n _ => (dig_pos n).le) hk
  have hh : (dig k)^2 ≤ hs L := Finset.single_le_sum (fun n _ => sq_nonneg (dig n)) hk
  have he : (dig k)^2 + hs (L.erase k) = hs L := Finset.add_sum_erase L (fun n => (dig n)^2) hk
  have hr : 0 ≤ hs R := Finset.sum_nonneg fun n _ => sq_nonneg (dig n)
  have z : 0 < (dig k)^2 := sq_pos_of_pos (dig_pos k)
  have d : hs R < hs L := by linarith [h1.2]
  have dz : (9/10 : ℝ) * dig k ≤ xs L - xs R := by linarith [h1.1, dig_pos k]
  have pp : 0 ≤ (9/10 : ℝ) * dig k := by have := dig_pos k; positivity
  have dd := (sq_le_sq₀ pp (pp.trans dz)).2 dz
  refine ⟨d, ?_⟩
  rw [abs_of_pos (sub_pos.mpr d)]; nlinarith [h2.2]

private lemma cancelSum (s t : Finset ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ s, f n) - ∑ n ∈ t, f n = (∑ n ∈ s \ t, f n) - ∑ n ∈ t \ s, f n := by
  have h := Finset.sum_inter_add_sum_sdiff s t f
  have h' := Finset.sum_inter_add_sum_sdiff t s f
  rw [Finset.inter_comm t s] at h'; linarith

private lemma radix {s t : Finset ℕ} (sc : s.card ≤ 4) (tc : t.card ≤ 4) (hne : s ≠ t) :
    hs s ≠ hs t ∧ |hs s - hs t| < 2 * (xs s - xs t)^2 := by
  classical
  let L := s \ t; let R := t \ s
  have lc : L.card ≤ 4 := (Finset.card_le_card Finset.sdiff_subset).trans sc
  have rc : R.card ≤ 4 := (Finset.card_le_card Finset.sdiff_subset).trans tc
  have ne : (L ∪ R).Nonempty := by
    by_cases h : s ⊆ t
    · have ht : ¬t ⊆ s := fun ht => hne (Finset.Subset.antisymm h ht)
      obtain ⟨a,ha⟩ := Finset.sdiff_nonempty.mpr ht
      exact ⟨a, Finset.mem_union_right L ha⟩
    · obtain ⟨a,ha⟩ := Finset.sdiff_nonempty.mpr h
      exact ⟨a, Finset.mem_union_left R ha⟩
  let k := (L ∪ R).max' ne
  have hk := (L ∪ R).max'_mem ne
  have maxL (n) (hn : n ∈ L) : n ≤ k := Finset.le_max' _ _ (Finset.mem_union_left R hn)
  have maxR (n) (hn : n ∈ R) : n ≤ k := Finset.le_max' _ _ (Finset.mem_union_right L hn)
  have dis {a} (hl : a ∈ L) (hr : a ∈ R) : False := (Finset.mem_sdiff.mp hl).2 (Finset.mem_sdiff.mp hr).1
  have hH : hs s - hs t = hs L - hs R := cancelSum _ _ _
  have hX : xs s - xs t = xs L - xs R := cancelSum _ _ _
  rcases Finset.mem_union.mp hk with h|h
  · obtain ⟨h1,h2⟩ := dominant lc rc h maxL (fun n hn => lt_of_le_of_ne (maxR n hn) (by rintro rfl; exact dis h hn))
    exact ⟨by linarith, by rwa [hH,hX]⟩
  · obtain ⟨h1,h2⟩ := dominant rc lc h maxR (fun n hn => lt_of_le_of_ne (maxL n hn) (by rintro rfl; exact dis hn h))
    refine ⟨by linarith, ?_⟩; rw [hH,hX,abs_sub_comm]; nlinarith

private abbrev Dg := Fin 4 × Fin 4
private abbrev Slot := Fin 4 → Dg
private abbrev Col := Fin 4 × (Fin 3 → Dg)
private def del (t : Slot) : Fin 4 ↪ Col where
  toFun j := (j, j.removeNth t)
  inj' := fun _ _ h => congrArg Prod.fst h
private def bas (t : Slot) : Fin 4 := ∑ j, (t j).1
private def hol : Slot := fun _ => (0,0)
private lemma enough (c : Col) : ∃ a : Fin 3 → Slot, Function.Injective a ∧
    ∀ i, a i ≠ hol ∧ del (a i) (bas (a i)) = c := by
  obtain ⟨d,f⟩ := c
  let r : Fin 4 := d - ∑ j, (f j).1
  let a : Fin 3 → Slot := fun i => d.insertNth (α := fun _ => Dg) (r,i.succ) f
  have same (i) : a i d = (r, i.succ) := Fin.insertNth_apply_same ..
  refine ⟨a, ?_, ?_⟩
  · intro i j h
    have eqd := congrFun h d
    rw [same,same] at eqd
    exact Fin.succ_injective _ (congrArg Prod.snd eqd)
  · intro i
    constructor
    · intro h
      apply Fin.succ_ne_zero i
      have hd := congrFun h d
      rw [same] at hd
      exact congrArg Prod.snd hd
    · have hb : bas (a i) = d := by
        rw [bas, Fin.sum_univ_succAbove _ d, same]
        dsimp [a]; simp only [Fin.insertNth_apply_succAbove]; dsimp [r]; abel
      rw [hb]; change (d, d.removeNth (d.insertNth (α := fun _ => Dg) (r,i.succ) f)) = (d,f); rw [Fin.removeNth_insertNth]

private def code (j : Fin 4) (v : Dg) : ℕ := 16*j.val + 4*v.1.val + v.2.val
private lemma codeInj {i j : Fin 4} {v w : Dg} (h : code i v = code j w) : i=j ∧ v=w := by
  change 16*i.val + 4*v.1.val + v.2.val = 16*j.val + 4*w.1.val + w.2.val at h
  have hv1 := v.1.isLt; have hv2 := v.2.isLt; have hw1 := w.1.isLt; have hw2 := w.2.isLt
  exact ⟨Fin.ext (by omega), Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
private def st (t : Slot) : Finset ℕ := Finset.univ.image fun i => code i (t i)
private def col (c : Col) : Finset ℕ := Finset.univ.image fun i => code (c.1.succAbove i) (c.2 i)
private lemma memSt (t : Slot) (n : ℕ) : n ∈ st t ↔ ∃ j, code j (t j) = n := by simp [st]
private lemma memCol (c : Col) (n : ℕ) : n ∈ col c ↔ ∃ j, code (c.1.succAbove j) (c.2 j) = n := by simp [col]
private lemma stInj : Function.Injective st := by
  intro t u h; funext j
  have hh := (memSt t _).2 ⟨j,rfl⟩; rw [h] at hh
  obtain ⟨l,hl⟩ := (memSt u _).1 hh
  obtain ⟨rfl,hr⟩ := codeInj hl
  exact hr.symm
private lemma colInj : Function.Injective col := by
  rintro ⟨d,s⟩ ⟨e,t⟩ h
  have hde : d=e := by
    by_contra hn; obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hn
    have hh := (memCol (e,t) _).2 ⟨j,rfl⟩
    rw [← h] at hh; obtain ⟨l,hl⟩ := (memCol (d,s) _).1 hh
    exact Fin.succAbove_ne d l ((codeInj hl).1.trans hj)
  subst e
  have hst : s=t := by
    funext j; have hh := (memCol (d,s) _).2 ⟨j,rfl⟩
    rw [h] at hh; obtain ⟨l,hl⟩ := (memCol (d,t) _).1 hh
    obtain ⟨he,hr⟩ := codeInj hl
    have : l=j := Fin.succAbove_right_injective he
    subst l; exact hr.symm
  cases hst; rfl
private lemma miss (t : Slot) (d : Fin 4) : code d (t d) ∉ col (del t d) := by
  intro h; obtain ⟨j,hj⟩ := (memCol _ _).1 h
  exact Fin.succAbove_ne d j (codeInj hj).1
private lemma facet (t : Slot) (d : Fin 4) : st t = insert (code d (t d)) (col (del t d)) := by
  ext n; rw [memSt,Finset.mem_insert,memCol]; constructor
  · rintro ⟨j,rfl⟩; by_cases h : j=d
    · exact Or.inl (by rw [h])
    · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq h
      exact Or.inr ⟨l, by change code (d.succAbove l) (t (d.succAbove l)) = _; rw [hl]⟩
  · rintro (rfl|⟨j,rfl⟩)
    · exact ⟨d,rfl⟩
    · exact ⟨d.succAbove j,rfl⟩
private lemma stCard (t : Slot) : (st t).card ≤ 4 := Finset.card_image_le.trans (by simp)
private lemma colCard (c : Col) : (col c).card ≤ 4 := Finset.card_image_le.trans (by simp)

end
end E97.PaletteConstruction

namespace E97
open PaletteConstruction
/-- A radix-coded palette with four disjoint blocks of sixteen digits. -/
noncomputable def palette : Palette where
  T := Slot
  C := Col
  fac := del
  base := bas
  hole := hol
  enough := enough
  xt := fun t => xs (st t)
  xc := fun c => xs (col c)
  ht := fun t => hs (st t)
  hc := fun c => hs (col c)
  inyt := by
    intro s t h; by_contra ne
    exact (radix (stCard s) (stCard t) (fun z => ne (stInj z))).1 h
  inyc := by
    intro s t h; by_contra ne
    exact (radix (colCard s) (colCard t) (fun z => ne (colInj z))).1 h
  gapt := fun s t ne => (radix (stCard s) (stCard t) (fun z => ne (stInj z))).2
  gapc := fun s t ne => (radix (colCard s) (colCard t) (fun z => ne (colInj z))).2
  step := by
    intro t d; rw [facet t d]; simp [xs, hs, Finset.sum_insert, miss]
end E97
