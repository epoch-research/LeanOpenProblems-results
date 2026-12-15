import Submission.Core
import Submission.HighCycle

/-! # Constructing a dense core from a pentagon with high-degree vertices -/

open SimpleGraph Finset
namespace Erdos23.Pentagon
noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- High-degree common neighbors of the two neighbors of `i` on the pentagon. -/
def cell (S : V → Prop) (c : I → V) (i : I) (x : V) : Prop :=
  S x ∧ G.Adj (c (i+1)) x ∧ G.Adj (c (i+4)) x

omit [Fintype V] in
lemma cell_link (S : V → Prop) (c : I → V) {x : V} {i j : I}
    (hx : cell G S c i x) (hj : link i j) : G.Adj (c j) x := by
  rcases (alt _ _).mp hj with rfl|rfl
  · exact hx.2.1
  · exact hx.2.2

omit [Fintype V] in
lemma cell_edge (h : G.CliqueFree 3) (S : V → Prop) (c : I → V) (x y : V) (i j : I)
    (hx : cell G S c i x) (hy : cell G S c j y) (he : G.Adj x y) : link i j := by
  by_contra hn
  obtain ⟨k,hk,hk'⟩ := coincide i j hn
  exact no_three G h (cell_link G S c hx hk) (cell_link G S c hy hk') he

lemma cell_degree (h : G.CliqueFree 3) (S : V → Prop) (c : I → V)
    {i : I} {x : V} (hx : cell G S c i x) :
    d G x ≤ sz (gap (cell G S c)) + near G x (cell G S c (i+1)) +
      near G x (cell G S c (i+4)) := by
  let A := cell G S c
  unfold d sz near
  rw [← sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have hp (j : I) := mul_nonneg (a_nonneg G x y) (zero_ind (A j y))
  have hp' := zero_ind (gap A y)
  by_cases hxy : G.Adj x y
  · by_cases hg : gap A y
    · have hw : ind (gap A y) = 1 := yes hg
      unfold A at *
      linarith only [hw,hp (i+1),hp (i+4),a_le G x y]
    · unfold gap at hg
      obtain ⟨j,hj⟩ := not_not.mp hg
      rcases (alt i j).mp (cell_edge G h S c x y i j hx hj hxy) with rfl|rfl
      · have hw : ind (cell G S c (i+1) y) = 1 := yes hj
        rw [hw,mul_one]; unfold A at *
        linarith only [hp',hp (i+4)]
      · have hw : ind (cell G S c (i+4) y) = 1 := yes hj
        rw [hw,mul_one]; unfold A at *
        linarith only [hp',hp (i+1)]
  · rw [show a G x y = 0 by simp [a,hxy]]
    simp only [zero_mul,add_zero]; exact hp'

omit [Fintype V] in
lemma covers (h : G.CliqueFree 3) (c : I → V) (hc : ∀ i, G.Adj (c i) (c (i+1)))
    (x : V) : ∃ i, ∀ j, G.Adj (c j) x → link i j := by
  apply cover
  intro i j hij hi hj
  rcases hij with h1|h1
  · subst j; exact no_three G h (hc i) hi hj
  · subst i; exact no_three G h (hc j) hj hi

omit [Fintype V] in
lemma cell_disj (h : G.CliqueFree 3) (S : V → Prop) (c : I → V)
    (hc : ∀ i, G.Adj (c i) (c (i+1))) (x : V) (i j : I)
    (hi : cell G S c i x) (hj : cell G S c j x) : i = j := by
  obtain ⟨k,hk⟩ := covers G h c hc x
  have aux : ∀ r s : I, link s (r+1) → link s (r+4) → r=s := by unfold link; decide
  have eq (r : I) (hr : cell G S c r x) : r=k := aux _ _ (hk _ hr.2.1) (hk _ hr.2.2)
  exact (eq _ hi).trans (eq _ hj).symm

omit [Fintype V] in
lemma cycle_count (h : G.CliqueFree 3) (S : V → Prop) (c : I → V)
    (hc : ∀ i, G.Adj (c i) (c (i+1))) (x : V) :
    (∑ i, a G (c i) x) + ind (gap (cell G S c) x) ≤ 2 + ind (¬ S x) := by
  obtain ⟨i,hi⟩ := covers G h c hc x
  have hs : ∑ j, a G (c (i+j)) x = ∑ j, a G (c j) x :=
    Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ => rfl
  have aux (j : I) (hj : ¬link i j) : a G (c j) x = 0 := by
    have hn : ¬G.Adj (c j) x := fun ht => hj (hi _ ht)
    simp [a,hn]
  have hl : ∀ r : I, ¬link r r ∧ ¬link r (r+2) ∧ ¬link r (r+3) := by unfold link; decide
  obtain ⟨h1,h2,h3⟩ := hl i
  rw [←hs,Fin.sum_univ_five,add_zero,aux _ h1,aux _ h2,aux _ h3,zero_add,add_zero,add_zero]
  by_cases hx : S x
  · by_cases ha : G.Adj (c (i+1)) x
    · by_cases hb : G.Adj (c (i+4)) x
      · have he : ¬gap (cell G S c) x := fun hg => hg ⟨i,hx,ha,hb⟩
        rw [no he]; linarith only [a_le G (c (i+1)) x,a_le G (c (i+4)) x,zero_ind (¬S x)]
      · rw [show a G (c (i+4)) x = 0 by simp [a,hb]]
        linarith only [a_le G (c (i+1)) x,ind_one (gap (cell G S c) x),zero_ind (¬S x)]
    · rw [show a G (c (i+1)) x = 0 by simp [a,ha]]
      linarith only [a_le G (c (i+4)) x,ind_one (gap (cell G S c) x),zero_ind (¬S x)]
  · rw [yes hx]
    linarith only [a_le G (c (i+1)) x,a_le G (c (i+4)) x,ind_one (gap (cell G S c) x)]

omit [Fintype V] in
lemma in_cell (S : V → Prop) (c : I → V) (hc : ∀ i, G.Adj (c i) (c (i+1)))
    (hS : ∀ i, S (c i)) (i : I) : cell G S c i (c i) := by
  have hi := hc (i+4)
  rw [←add4 i] at hi
  exact ⟨hS _,(hc _).symm,hi⟩

lemma five_sizes (w : I → ℝ) (i : I) :
    ∑ j, w j = w i + (w (i+2+1) + w (i+2+4)) + (w (i+3+1) + w (i+3+4)) := by
  have hs : ∑ j, w (i+j) = ∑ j, w j :=
    Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ => rfl
  rw [←hs,Fin.sum_univ_five,add_zero]
  simp only [add_assoc i,show (2:I)+1=3 from rfl,show (2:I)+4=1 from rfl,
    show (3:I)+1=4 from rfl,show (3:I)+4=2 from rfl]
  ring

lemma build_core {r : ℝ} (hr : 0 ≤ r) (hv : (Fintype.card V : ℝ) = 5*r)
    (h : G.CliqueFree 3) (S : V → Prop) (hs : sz (fun x => ¬ S x) ≤ r/35000)
    (hd : ∀ x, S x → 2*r-r/35000 ≤ d G x)
    (c : I → V) (hc : ∀ i, G.Adj (c i) (c (i+1))) (hS : ∀ i, S (c i)) :
    Core G r (cell G S c) := by
  let A := cell G S c
  have hcard : (Fintype.card I : ℝ) = 5 := by simp [I]
  have rest : sz (gap A) ≤ 6*r/35000 := by
    have h1 := sum_le_sum (s:=univ) fun x _ => cycle_count G h S c hc x
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hv,
      sum_comm (f := fun x i => a G (c i) x)] at h1
    have h2 := sum_le_sum (s:=univ) fun i _ => hd (c i) (hS i)
    rw [sum_const,card_univ,nsmul_eq_mul,hcard] at h2
    unfold d at h2
    unfold A sz
    unfold sz at hs
    linarith only [h1,h2,hs]
  have lower (i : I) : 2*r-r/5000 ≤ sz (A (i+1)) + sz (A (i+4)) := by
    have h1 : d G (c i) ≤ sz (gap A) + near G (c i) (A (i+1)) + near G (c i) (A (i+4)) :=
      cell_degree G h S c (in_cell G S c hc hS i)
    linarith only [rest,h1,hd _ (hS i),near_le G (c i) (A (i+1)),near_le G (c i) (A (i+4))]
  have hsum : ∑ i, sz (A i) ≤ 5*r := by
    unfold sz
    rw [sum_comm,←hv]
    have h1 (x : V) : ∑ i, ind (A i x) ≤ 1 := by
      by_cases hx : ∃ i, A i x
      · obtain ⟨i,hi⟩ := hx
        rw [sum_eq_single i]
        · exact ind_one _
        · intro j _ hj
          exact no (fun hx => hj (cell_disj G h S c hc x j i hx hi))
        · simp
      · have he (i : I) : ¬ A i x := fun hh => hx ⟨i,hh⟩
        simp [he]
    simpa using sum_le_sum (s:=univ) fun x _ => h1 x
  have upper (i : I) : sz (A i) ≤ r+r/2500 := by
    have he := five_sizes (fun j => sz (A j)) i
    linarith only [hsum,he,lower (i+2),lower (i+3)]
  refine ⟨cell_disj G h S c hc,cell_edge G h S c,?_,?_,?_,?_⟩
  · change sz (gap A) ≤ _; linarith only [hr,rest]
  · intro i; change sz (A i) ≤ _; linarith only [hr,upper i]
  · intro i; change _ ≤ sz (A (i+1)) + sz (A (i+4)); linarith only [hr,lower i]
  · intro x i j hx hj
    have h1 : d G x ≤ sz (gap A) + near G x (A (i+1)) + near G x (A (i+4)) :=
      cell_degree G h S c hx
    have h2 : 2*r-r/5000 ≤ near G x (A (i+1)) + near G x (A (i+4)) := by
      linarith only [h1,rest,hd x hx.1]
    change sz (A j) - _ ≤ near G x (A j)
    rcases (alt _ _).mp hj with rfl|rfl <;>
      linarith only [h2,upper (i+1),upper (i+4),near_le G x (A (i+1)),near_le G x (A (i+4))]

end
end Erdos23.Pentagon
