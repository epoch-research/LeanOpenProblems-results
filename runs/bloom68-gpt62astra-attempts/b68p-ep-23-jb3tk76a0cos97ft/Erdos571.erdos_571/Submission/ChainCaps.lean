import Submission.ChainGlue

/-!
# The finite two-edge scaffold: strand coordinates

In an even stretch cap every pair of steps; in an odd stretch cap the two
steps nearest the primary on the observed side. `group` is the *forest
number*, **not** the host side. No host counting is used here.
-/
namespace E571.Chain
open SimpleGraph Piece Finset

structure Layout (k : ℕ) where
  hk : 2 ≤ k
  base : Bool
  seen : Bool
  even_side : k % 2 = 0 → base = seen

namespace Layout
variable {k : ℕ} (L : Layout k)

def near (i : ℕ) : Prop := side k L.base (.core i) = L.seen
instance (i : ℕ) : Decidable (L.near i) := inferInstanceAs (Decidable (_ = _))

def Long : Strand → Prop | .guard _ => False | _ => True
instance (s : Strand) : Decidable (Long s) := by cases s <;> unfold Long <;> infer_instance

theorem long_len {s : Strand} (h : Long s) : s.len k = k := by cases s <;> simp_all [Long]

/-- Start (in forward strand coordinates) of a deleted two-edge cap. -/
def Cap (s : Strand) (d : ℕ) := Long s ∧ d+2 ≤ k ∧
  if k%2 = 0 then d%2 = 0 else d = (if L.near s.index then 0 else k-2)

/-- All actual guard edges; additionally, for odd `k`, the pendant stubs. -/
def Keep (s : Strand) (d : ℕ) := ¬ Long s ∨ k%2 ≠ 0 ∧
  (if L.near s.index then 2 ≤ d else d < k-2)

noncomputable def caps (S : Piece) : Finset ((_ : Strand) × ℕ) := open Classical in
  S.sigma fun s => (range k).filter (L.Cap s)

@[simp] theorem mem_caps {S : Piece} {s : Strand} {d : ℕ} : ⟨s,d⟩ ∈ L.caps S ↔ s ∈ S ∧ L.Cap s d := by
  classical
  simp only [caps,mem_sigma,mem_filter,mem_range]; constructor
  · exact fun hh => ⟨hh.1,hh.2.2⟩
  · rintro ⟨hs,hc⟩; exact ⟨hs,by have := hc.2.1; omega,hc⟩

/-- Every step is retained or is exactly one of the two steps of a cap. -/
theorem split_step {s : Strand} {d : ℕ} (hd : d < s.len k) :
    L.Keep s d ∨ ∃ a, L.Cap s a ∧ (d = a ∨ d = a+1) := by
  by_cases hl : Long s
  · rw [long_len hl] at hd
    have hk := L.hk
    by_cases he : k%2=0
    · right
      by_cases e : d%2=0
      · exact ⟨d,⟨hl,by omega,by simpa [he] using e⟩,Or.inl rfl⟩
      · exact ⟨d-1,⟨hl,by omega,by simp only [if_pos he]; omega⟩,Or.inr (by omega)⟩
    · by_cases hn : L.near s.index
      · by_cases h : 2 ≤ d
        · exact Or.inl (Or.inr ⟨he,by simpa only [if_pos hn] using h⟩)
        · exact Or.inr ⟨0,⟨hl,hk,by simp only [if_neg he,if_pos hn]⟩,by omega⟩
      · by_cases h : d < k-2
        · exact Or.inl (Or.inr ⟨he,by simpa only [if_neg hn] using h⟩)
        · exact Or.inr ⟨k-2,⟨hl,by omega,by simp only [if_neg he,if_neg hn]⟩,by omega⟩
  · exact Or.inl (Or.inl hl)

def middleAt (i d : ℕ) : Prop := 0 < d ∧ d < k ∧
  if k%2=0 then d%2=1 else d = (if L.near i then 1 else k-1)

def Middle : Role → Prop | .link i d | .arm i _ d => L.middleAt i d | _ => False

theorem middle_point {s : Strand} (hl : Long s) (d : ℕ) : L.Middle (s.point k d) ↔ L.middleAt s.index d := by
  cases s <;> simp only [Long] at hl <;> by_cases z : d = 0 <;> by_cases e : d = k <;>
    simp [Strand.point,z,e,Middle,middleAt,show k ≠ 0 by have := L.hk; omega] <;> intros <;> rfl

theorem cap_middle {s : Strand} {a : ℕ} (h : L.Cap s a) : L.Middle (s.point k (a+1)) ∧
    ¬ L.Middle (s.point k a) ∧ ¬ L.Middle (s.point k (a+2)) := by
  obtain ⟨hl,hb,he⟩ := h
  simp only [L.middle_point hl,middleAt]; split_ifs at * <;> omega

theorem kept_not_middle {s : Strand} {d : ℕ} (hm : L.Keep s d) (hd : d < s.len k) :
    ¬ L.Middle (s.point k d) ∧ ¬ L.Middle (s.point k (d+1)) := by
  rcases hm with hh|⟨he,hp⟩
  · cases s <;> simp_all [Long]; have := hd; subst d; simp [Middle]
  · by_cases hl : Long s
    · simp only [long_len hl] at hd
      simp only [L.middle_point hl,middleAt,if_neg he]; split_ifs at * <;> omega
    · cases s <;> simp_all [Long]; subst d; simp [Middle]

theorem mid_private {v : Role} (hm : L.Middle v) : ¬ Permanent k v := by
  cases v <;> simp [Middle,middleAt,Permanent] at *; omega

/-- Uniqueness of the private middle in the *power*, including its slice. -/
theorem middle_unique {t : ℕ} {i j : Fin t} {s r : Strand} {a b : ℕ} (hs : L.Cap s a) (hr : L.Cap r b)
    (eqn : stamp (Permanent k) i (s.point k (a+1)) = stamp (Permanent k) j (r.point k (b+1))) :
    i = j ∧ s = r ∧ a = b := by
  have hi := congrArg Prod.fst eqn
  have he := congrArg Prod.snd eqn
  refine ⟨?_,child_injective (by rw [long_len hs.1]; have := hs.2.1; omega) (by rw [long_len hr.1]; have := hr.2.1; omega) he⟩
  simpa [stamp,L.mid_private (L.cap_middle hs).1,L.mid_private (L.cap_middle hr).1] using hi

/-- Component number of a residual role: in an even stretch alternate in
units of two on the spine/arms. In an odd stretch the stub belongs to the
opposite primary, and a shared guard always belongs with its core copies. -/
def group (v : Role) : Bool :=
  if k%2=0 then decide (v.depth k / 2 % 2 = 1) else
    match v with
    | .core i | .guard i => decide (¬ L.near i)
    | .arm i _ d => if d = k then decide (L.near i) else true
    | .link _ _ => true

private theorem parity_step (N d : ℕ) (b : Bool) :
    xor b (decide ((N+d)%2=1)) = xor (xor b (decide (N%2=1))) (decide (d%2=1)) := by
  by_cases h : N%2=1 <;> by_cases h' : d%2=1 <;> cases b <;>
    simp only [h,h',decide_true,decide_false,Bool.xor_true,Bool.xor_false,Bool.true_xor,Bool.false_xor] <;>
    simp <;> omega

theorem side_at {s : Strand} {d : ℕ} (hd : d ≤ s.len k) : side k L.base (s.point k d) =
    xor (side k L.base (.core s.index)) (decide (d%2=1)) := by
  unfold side; rw [depth_point hd]; exact parity_step ..

theorem near_even (he : k%2=0) (i : ℕ) : L.near i := by
  apply (show side k L.base (.core i) = L.base from side_core_of_even (Nat.even_iff.mpr he) ..).trans (L.even_side he)

theorem near_succ (he : k%2 ≠ 0) (i : ℕ) : L.near (i+1) ↔ ¬ L.near i := by
  have hk : 0 < k := by have := L.hk; omega
  have hh := L.side_at (s := .link i) (show k ≤ (Strand.link i).len k from le_rfl)
  simp only [Strand.point_link_end hk,show k%2=1 by omega,decide_true,Bool.xor_true,Strand.index] at hh
  unfold near; rw [hh]; cases side k L.base (.core i) <;> cases L.seen <;> decide

private theorem group_odd_point {s : Strand} (hl : Long s) {d : ℕ} (_hd : d ≤ k) (he : k%2 ≠ 0) :
    L.group (s.point k d) = if d = 0 then decide (¬ L.near s.index) else if d = k then decide (L.near s.index) else true := by
  have hk := L.hk
  cases s with
  | guard i => contradiction
  | link i => by_cases hn : L.near i <;> by_cases z : d = 0 <;> by_cases e : d = k <;>
      simp [Strand.point,group,he,L.near_succ he,z,e,hn,show k ≠ 0 by omega]
  | arm i j => by_cases hn : L.near i <;> by_cases z : d = 0 <;> by_cases e : d = k <;>
      simp [Strand.point,group,he,z,e,hn,show k ≠ 0 by omega]

theorem kept_group {s : Strand} {d : ℕ} (hm : L.Keep s d) (hd : d < s.len k) :
    L.group (s.point k d) = L.group (s.point k (d+1)) := by
  by_cases hl : Long s
  · have he := hm.resolve_left (not_not_intro hl)
    rw [long_len hl] at hd
    simp only [L.group_odd_point hl hd.le he.1,L.group_odd_point hl hd he.1]
    obtain ⟨_,h⟩ := he; split_ifs at h <;> split_ifs <;> simp_all <;> omega
  · cases s with
    | guard i =>
      have h : d = 0 := by simpa using hd
      subst d; have hm := Nat.mul_mod k i 2
      by_cases he : k%2=0
      · have h : k*i%2=0 := by rw [Nat.mul_mod,he]; simp
        have hh : (k*i+1)/2 = k*i/2 := by omega
        simp [group,he,hh]
      · simp [group,he]
    | link i => exact (hl trivial).elim
    | arm i j => exact (hl trivial).elim

theorem cap_group {s : Strand} {d : ℕ} (h : L.Cap s d) : L.group (s.point k d) ≠ L.group (s.point k (d+2)) := by
  obtain ⟨hl,hb,hc⟩ := h
  by_cases he : k%2=0
  · have h₁ : d ≤ s.len k := by rw [long_len hl]; omega
    have h₂ : d+2 ≤ s.len k := long_len hl ▸ hb
    simp only [group,if_pos he,depth_point h₁,depth_point h₂,ne_eq,decide_eq_decide]
    omega
  · simp only [L.group_odd_point hl (show d ≤ k by omega) he,L.group_odd_point hl hb he]
    simp only [if_neg he] at hc; have hk := L.hk; split_ifs at hc <;> subst d <;> split_ifs <;> simp_all; omega

theorem cap_side {s : Strand} {d : ℕ} (h : L.Cap s d) :
    side k L.base (s.point k d) = L.seen ∧ side k L.base (s.point k (d+2)) = L.seen := by
  obtain ⟨hl,hb,hc⟩ := h
  rw [L.side_at (s := s) (d := d) (by rw [long_len hl]; omega),L.side_at (s := s) (d := d+2) (by rw [long_len hl]; omega)]
  by_cases he : k%2=0
  · rw [if_pos he] at hc; rw [show side k L.base (.core s.index) = L.seen from L.near_even he _]
    simp [show d%2 ≠ 1 by omega]
  · rw [if_neg he] at hc; split_ifs at hc with hn <;> subst d
    · rw [show side k L.base (.core s.index) = L.seen from hn]; simp
    · have hk := L.hk
      have h₁ : (k-2)%2 = 1 := by omega
      have h₂ : (k-2+2)%2 = 1 := by omega
      change side k L.base (.core s.index) ≠ L.seen at hn
      simp only [h₁,h₂,decide_true,Bool.xor_true,and_self]
      exact (show ∀ x y : Bool, x ≠ y → (!x) = y by decide) _ _ hn

end Layout
end E571.Chain
