import Submission.Reciprocals

/-! Selecting a proper cube of primes common to a dense set of incidences. -/
namespace Erdos431.Cube
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {X ι : Type} [Fintype X] [Nonempty X] {P b : ℕ}

theorem sum_sind {T : Type} (s : Finset T) (p : T → Prop) [DecidablePred p] :
    ∑ x ∈ s, ind (p x) = #(s.filter p) := by
  rw [card_filter]
  exact sum_congr rfl fun x _ ↦ by by_cases h : p x <;> simp [h]

private theorem diff_count (A : Finset ℕ) (h : A ⊆ range P) :
    (#A)^2 ≤ 2 * ∑ d ∈ range P, #{n ∈ A | n+d ∈ A} := by
  let f (n m : ℕ) := ind (n ≤ m)
  have hf (n : ℕ) : ∑ m ∈ A, f n m ≤ ∑ d ∈ range P, ind (n+d ∈ A) := by
    unfold f
    rw [sum_sind, sum_sind]
    refine card_le_card_of_injOn (fun x ↦ x-n) (fun m hm ↦ ?_) ?_
    · obtain ⟨hm,hn⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.sub_le ..).trans_lt (mem_range.mp (h hm))),
        by rwa [Nat.add_sub_of_le hn]⟩
    · intro x hx y hy he
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      dsimp at he; omega
  have ht : (#A)^2 ≤ ∑ n ∈ A, ∑ m ∈ A, (f n m + f m n) := by
    have h1 : (#A)^2 = ∑ _n ∈ A, ∑ _m ∈ A, (1:ℕ) := by simp [sq]
    rw [h1]
    refine sum_le_sum fun n _ ↦ sum_le_sum fun m _ ↦ ?_
    rcases le_total n m with hn|hn <;> simp [f,hn]
  simp only [sum_add_distrib] at ht
  conv_rhs at ht => rhs; rw [sum_comm]
  rw [two_mul]
  refine ht.trans (Nat.add_le_add ?_ ?_) <;>
    refine (sum_le_sum (s := A) fun n _ ↦ hf n).trans (le_of_eq ?_) <;>
    rw [sum_comm] <;> simp only [sum_sind]

private theorem choose_shift (A : X → Finset ℕ) (h : ∀ x, A x ⊆ range P) (hP : 0 < P)
    (hd : Fintype.card X * P ≤ b * ∑ x, #(A x)) (D : Finset ℕ) (hD : 8*b^2*#D ≤ P) :
    ∃ d : ℕ, d ∉ D ∧ Fintype.card X * P ≤
      8*b^2 * ∑ x, #{n ∈ A x | n+d ∈ A x} := by
  let T d := ∑ x, #{n ∈ A x | n+d ∈ A x}
  let N := Fintype.card X
  have hN : 0 < N := Fintype.card_pos
  have hT : ∑ x, (#(A x))^2 ≤ 2 * ∑ d ∈ range P, T d := by
    unfold T
    rw [sum_comm (s := range P),mul_sum]
    exact sum_le_sum fun x _ ↦ diff_count _ (h x)
  have hl : N * P^2 ≤ 2*b^2*∑ d ∈ range P, T d := by
    have hu := cs_nat univ (fun x ↦ #(A x))
    rw [card_univ] at hu
    apply Nat.le_of_mul_le_mul_left _ hN
    calc
      _ = (Fintype.card X*P)^2 := by unfold N; ring
      _ ≤ (b * ∑ x, #(A x))^2 := Nat.pow_le_pow_left hd _
      _ ≤ b^2*(N * (2 * ∑ d ∈ range P, T d)) := by
        rw [mul_pow]; exact Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_left _ hT))
      _ = _ := by ring
  by_contra! hc
  have ht (d : ℕ) : 8*b^2*T d ≤ N*P + if d ∈ D then 8*b^2*(N*P) else 0 := by
    split
    · refine (Nat.mul_le_mul_left _ ?_).trans (Nat.le_add_left _ _)
      calc
        _ ≤ ∑ _x : X, P := sum_le_sum fun x _ ↦ (card_filter_le _ _).trans
          ((card_le_card (h x)).trans (card_range _).le)
        _ = _ := by simp [N]
    · rename_i hn; rw [add_zero]; exact (hc d hn).le
  have hu : 8*b^2*(∑ d ∈ range P, T d) ≤ 2*N*P^2 := by
    calc
      _ ≤ ∑ d ∈ range P, (N*P + if d ∈ D then 8*b^2*(N*P) else 0) := by
        rw [mul_sum]; exact sum_le_sum fun d _ ↦ ht d
      _ = P*(N*P) + #(filter (· ∈ D) (range P)) * (8*b^2*(N*P)) := by
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range]; simp
      _ ≤ P*(N*P) + #D * (8*b^2*(N*P)) := Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (card_le_card fun d hd ↦ (mem_filter.mp hd).2)) _
      _ = P*(N*P) + (8*b^2*#D) * (N*P) := by ring
      _ ≤ P*(N*P) + P*(N*P) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hD) _
      _ = _ := by ring
  nlinarith only [hl,hu,show 0 < N*P^2 by positivity]

variable [Fintype ι] [DecidableEq ι]

def delta (d : ι → ℕ) (i : Vertex ι) := ∑ j, if i j then d j else 0

def cubeLoss (b n : ℕ) : ℕ := Nat.rec b (fun _ a ↦ 8*a^2) n

theorem cubeLoss_step (b n : ℕ) : cubeLoss b (n+1) = 8*(cubeLoss b n)^2 := rfl

theorem cubeLoss_mono (b : ℕ) : Monotone (cubeLoss b) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [cubeLoss_step]
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (cubeLoss b n)]

def ProperOn (d : ι → ℕ) (s : Finset ι) := (∀ i ∉ s, d i = 0) ∧
  ∀ i j, delta d i = delta d j → ∀ k ∈ s, i k = j k

def forbidden (d : ι → ℕ) : Finset ℕ :=
  univ.image fun v : Vertex ι × Vertex ι ↦ delta d v.1 - delta d v.2

theorem delta_upd {s : Finset ι} {k : ι} {d : ι → ℕ} (h : ProperOn d s) (hk : k ∉ s)
    (u : ℕ) (i : Vertex ι) : delta (Function.update d k u) i = delta d i + if i k then u else 0 := by
  unfold delta
  rw [← sum_erase_add _ _ (mem_univ k),← sum_erase_add univ (fun j ↦ if i j then d j else 0) (mem_univ k)]
  simp only [Function.update_self,h.1 k hk,ite_self,add_zero]
  congr 1
  exact sum_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]

theorem ProperOn.extend {s : Finset ι} {k : ι} {d : ι → ℕ} (h : ProperOn d s) (hk : k ∉ s)
    {u : ℕ} (hu : u ∉ forbidden d) : ProperOn (Function.update d k u) (insert k s) := by
  have hn (i j : Vertex ι) : delta d i - delta d j ≠ u := fun eq ↦
    hu (mem_image.mpr ⟨(i,j),mem_univ _,eq⟩)
  constructor
  · intro i hi
    simp only [mem_insert,not_or] at hi
    simp [hi.1,h.1 i hi.2]
  intro i j he
  rw [delta_upd h hk,delta_upd h hk] at he
  have heq : i k = j k := by
    have := hn i j
    have := hn j i
    cases hx : i k <;> cases hy : j k <;> simp [hx,hy] at he ⊢ <;> omega
  rw [heq,add_left_inj] at he
  intro l hl
  rcases mem_insert.mp hl with rfl|hl
  · exact heq
  · exact h.2 i j he l hl

open Classical in
def table (A : X → Finset ℕ) (d : ι → ℕ) (x : X) :=
  (A x).filter fun n ↦ ∀ i, n + delta d i ∈ A x

private theorem build_cube (A : X → Finset ℕ) (h : ∀ x, A x ⊆ range P) (hP : 0 < P)
    (hd : Fintype.card X * P ≤ b * ∑ x, #(A x))
    (hsize : cubeLoss b (Fintype.card ι) * (2^Fintype.card ι * 2^Fintype.card ι) ≤ P)
    (s : Finset ι) : ∃ d : ι → ℕ, ProperOn d s ∧
      Fintype.card X * P ≤ cubeLoss b #s * ∑ x, #(table A d x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 0,⟨by simp,by simp⟩,?_⟩
    have he (x : X) : table A (fun _ : ι ↦ 0) x = A x := by ext; simp [table,delta]
    simp only [he,card_empty]; exact hd
  | @insert k s hk ih =>
    obtain ⟨d,hd',hd⟩ := ih
    have hf : #(forbidden d) ≤ 2^Fintype.card ι * 2^Fintype.card ι := by
      refine card_image_le.trans ?_; simp [Vertex]
    have hl : 8 * (cubeLoss b #s)^2 * #(forbidden d) ≤ P := by
      rw [← cubeLoss_step,← card_insert_of_notMem hk]
      exact (Nat.mul_le_mul (cubeLoss_mono b (card_le_univ _)) hf).trans hsize
    obtain ⟨u,hu,hh⟩ := choose_shift (table A d)
      (fun x ↦ (filter_subset _ _).trans (h x)) hP hd (forbidden d) hl
    refine ⟨_,hd'.extend hk hu,?_⟩
    rw [card_insert_of_notMem hk,cubeLoss_step]
    refine hh.trans (Nat.mul_le_mul_left _ (sum_le_sum fun x _ ↦ card_le_card fun n hn ↦ ?_))
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    obtain ⟨hm,hn⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hm,fun i ↦ ?_⟩
    rw [delta_upd hd' hk]
    split
    · rw [add_comm (delta d i),← add_assoc]
      exact (mem_filter.mp hn').2 i
    · simpa using hn i

/-- A family of dense sets of integers has a proper affine cube present
simultaneously in many members. -/
theorem select_cube (A : X → Finset ℕ) (h : ∀ x, A x ⊆ range P) (hP : 0 < P)
    (hd : Fintype.card X * P ≤ b * ∑ x, #(A x))
    (hsize : cubeLoss b (Fintype.card ι) * (2^Fintype.card ι * 2^Fintype.card ι) ≤ P) :
    ∃ (n : ℕ) (d : ι → ℕ), Function.Injective (fun i ↦ n + delta d i) ∧
      Dense (fun x ↦ ∀ i, n + delta d i ∈ A x) (cubeLoss b (Fintype.card ι)) := by
  classical
  obtain ⟨d,hd',hm⟩ := build_cube A h hP hd hsize (univ : Finset ι)
  rw [card_univ] at hm
  have hu : ∑ _n ∈ range P, Fintype.card X ≤
      ∑ n ∈ range P, cubeLoss b (Fintype.card ι) * ∑ x, ind (∀ i, n + delta d i ∈ A x) := by
    rw [sum_const,card_range,smul_eq_mul,mul_comm,← mul_sum,sum_comm]
    refine hm.trans (Nat.mul_le_mul_left _ (sum_le_sum fun x _ ↦ ?_))
    rw [sum_sind]
    exact card_le_card fun n hn ↦ mem_filter.mpr ⟨h x (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
  obtain ⟨n,_,hn⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hP.ne') hu
  exact ⟨n,d,fun i j he ↦ funext fun k ↦ hd'.2 i j (Nat.add_left_cancel he) k (mem_univ _),hn⟩

theorem Dense.exists {U : Type} [Fintype U] [Nonempty U] {P : U → Prop} (h : Dense P b) :
    ∃ x, P x := by
  by_contra! hn
  unfold Dense at h
  simp only [fun x ↦ ind_neg (hn x),sum_const_zero,mul_zero] at h
  exact Fintype.card_pos.not_ge h

variable {N a : ℕ} [Fact N.Prime] [NeZero (2:ZMod N)] {J I : Type}
  [Fintype J] [DecidableEq J] [Fintype I] [Nonempty I]

/-- From many incidences (prime, anchor, increment), extract a dense set
of increments obeying a single box identity. All cardinalities and losses
in this statement are explicit. -/
theorem frequency_descent {V : Finset (J → ZMod N)} {α : (J → ZMod N) → ZMod N}
    {f : I → ZMod N} {E : Finset (ZMod N)} {β : (J → I) → ZMod N} {R : (J → I) → Prop}
    (A : ((J → ZMod N) × (J → I)) → Finset ℕ)
    (hL : Lines V α a) (ha : 1 ≤ a) (hb : 1 ≤ b) (he : E.Nonempty) (hP : 0 < P)
    (hs : ∀ x, A x ⊆ range P) (hp : ∀ x, ∀ p ∈ A x, p.Prime)
    (hc : ∀ h k, ∀ p ∈ A (h,k), ∀ s, shift f (p : ZMod N) s h k ∈ V)
    (hg : ∀ h k, ∀ p ∈ A (h,k), (p : ZMod N) * box α f p h k - β k ∈ E)
    (hR : ∀ h k, ∀ p ∈ A (h,k), R k)
    (hd : Fintype.card ((J → ZMod N) × (J → I)) * P ≤ b * ∑ x, #(A x))
    (hj : Fintype.card J < Fintype.card ι)
    (hsize : cubeLoss b (Fintype.card ι) * (2^Fintype.card ι * 2^Fintype.card ι) ≤ P)
    (hN : 2^Fintype.card ι * P ^ (2^Fintype.card ι) < N) (hPN : P < N) :
    ∃ v c, Dense (fun k ↦ R k ∧ mixed β k v = c)
      (cost (2^Fintype.card ι) a (cubeLoss b (Fintype.card ι)) (Fintype.card J) *
      (#E^(2^Fintype.card ι))^(2^Fintype.card J)) := by
  obtain ⟨n,d,hi,h⟩ := select_cube A hs hP hd hsize
  let q (i : Vertex ι) := n + delta d i
  let p (j : ι) := (d j : ZMod N)
  let G (h : J → ZMod N) (k : J → I) := ∀ i, q i ∈ A (h,k)
  obtain ⟨x,hx⟩ := h.exists
  have hq (i : Vertex ι) : (q i).Prime := hp x _ (hx i)
  have hu (i : Vertex ι) : q i ≤ P := le_of_lt (mem_range.mp (hs x (hx i)))
  have hcq : affine (n : ZMod N) p = fun i ↦ (q i : ZMod N) := by
    funext i; simp [affine,q,p,delta]
  have hb' : 1 ≤ cubeLoss b (Fintype.card ι) := hb.trans (cubeLoss_mono b (Nat.zero_le _))
  refine descent (G := G) (p₀ := n) (p := p) (f := f) hL ha hb' he ?_ ?_ ?_ ?_ ?_ hj h
  · rw [hcq]; exact fun h k g i ↦ hc h k _ (g i)
  · rw [hcq]; exact fun h k g i ↦ hg h k _ (g i)
  · exact fun h k g ↦ hR h k _ (g (fun _ ↦ false))
  · rw [hcq]; intro i
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ ((hu i).trans_lt hPN).not_ge (Nat.le_of_dvd (hq i).pos hd)
  · rw [hcq]; exact reciprocal_ne_zero q hq hi hP hu hN hPN
end
end Erdos431.Cube
