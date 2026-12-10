import FormalConjecturesUtil

/-! # Two anchored witnesses for surviving marked pairs

For two unary label maps of an arbitrary marked roster with bounded pair fibers, a
dense roster admits two fixed anchor labels joined by a *true mark*. On a dense
subroster, all the other corners of the anchored rectangle are supplied by true
marks as well. No independent list of geometric coincidences or simple-edge model
is required, and the witnesses retain every other coordinate the original mark had.
-/
noncomputable section
open scoped Classical
namespace Erdos104.AnchorRectangle
open Finset
variable {E U V : Type*} [DecidableEq U] [DecidableEq V]

def Cap (R : Finset E) (b : E→U) (c : E→V) (k : ℕ) :=
  ∀ i j,(R.filter (fun e ↦ b e=i ∧ c e=j)).card ≤ k

def Joined (R : Finset E) (b : E→U) (c : E→V) (i : U) (j : V) := ∃ e∈R, b e=i ∧ c e=j

private theorem cap_mono {M R : Finset E} {b : E→U} {c : E→V} {k} (h : Cap M b c k) (hr : R⊆M) : Cap R b c k :=
  fun i j ↦ (card_le_card (filter_subset_filter _ hr)).trans (h i j)
private theorem cap_swap {R : Finset E} {b : E→U} {c : E→V} {k} (h : Cap R b c k) : Cap R c b k := fun i j ↦ by
  simpa only [and_comm] using h j i

private theorem degree_to (R : Finset E) (b : E→U) (c : E→V) {k} (hk : Cap R b c k) (i : U)
    (T : Finset V) (hT : ∀ e∈R,b e=i → c e∈T) :
    (R.filter (fun e ↦ b e=i)).card ≤ k*T.card :=
  card_le_mul_card_image_of_maps_to (f := c) (fun e he ↦ hT e (mem_filter.mp he).1 (mem_filter.mp he).2) k
    (fun j _ ↦ by simpa only [filter_filter] using hk i j)

/-- One star pivot `j` whose actual neighbors' incident marks capture at least the
square density fraction. -/
theorem pivot (R : Finset E) (b : E→U) (c : E→V) (hR : R.Nonempty) {k} (hk : Cap R b c k) :
    ∃ j∈R.image c, R.card^2 ≤ k*(R.image b).card*(R.image c).card*(R.filter (fun e ↦ Joined R b c (b e) j)).card := by
  let X := R.image b; let Y := R.image c
  let S i := R.filter (fun e ↦ b e=i)
  let T i := Y.filter (fun j ↦ Joined R b c i j)
  let A j := R.filter (fun e ↦ Joined R b c (b e) j)
  have hdeg (i : U) : (S i).card ≤ k*(T i).card := degree_to R b c hk i _ (fun e he h ↦
    mem_filter.mpr ⟨mem_image_of_mem _ he,e,he,h,rfl⟩)
  have sum_i : ∑ i∈X, (S i).card*(T i).card = ∑ e∈R,(T (b e)).card := by
    rw [← sum_fiberwise_of_maps_to (g := b) (s := R) (t := X) (fun e he ↦ mem_image_of_mem _ he) (fun e ↦ (T (b e)).card)]
    apply sum_congr rfl; intro i _
    calc
      _ = ∑ _e∈S i, (T i).card := by simp
      _ = _ := sum_congr rfl fun e he ↦ congrArg (fun x ↦ (T x).card) (show b e=i from (mem_filter.mp he).2).symm
  have sum_j : ∑ e∈R,(T (b e)).card = ∑ j∈Y,(A j).card := by
    simp only [T,A,card_eq_sum_ones,sum_filter]; rw [sum_comm]
  obtain ⟨j,hj,hmax⟩ := exists_max_image Y (fun j ↦ (A j).card) (hR.image _)
  have hjSum : (∑ j∈Y,(A j).card) ≤ Y.card*(A j).card := (sum_le_sum hmax).trans_eq (by simp)
  have hC : R.card = ∑ i∈X,(S i).card := card_eq_sum_card_fiberwise (fun e he ↦ mem_image_of_mem _ he)
  refine ⟨j,hj,?_⟩
  change R.card^2 ≤ k*X.card*Y.card*(A j).card
  calc
    _ ≤ X.card * ∑ i∈X,(S i).card ^ 2 := hC ▸ sq_sum_le_card_mul_sum_sq
    _ ≤ X.card * ∑ i∈X,k*((S i).card*(T i).card) := by
      apply Nat.mul_le_mul_left; apply sum_le_sum; intro i _
      calc
        _ = (S i).card*(S i).card := sq _
        _ ≤ (S i).card*(k*(T i).card) := Nat.mul_le_mul_left _ (hdeg i)
        _ = _ := by ring
    _ ≤ X.card * (k*(Y.card*(A j).card)) := by rw [←mul_sum,sum_i,sum_j]; gcongr
    _ = _ := by ring

private theorem pivot_dense (M : Finset E) (b : E→U) (c : E→V) {k d n : ℕ} (hn : 0<n) (hk : Cap M b c k)
    (hX : (M.image b).card≤n) (hY : (M.image c).card≤n) (hd : n^2≤d*M.card) :
    ∃ j∈M.image c, ∃ S⊆M, n^2≤(k*d^2)*S.card ∧ ∀ e∈S, Joined M b c (b e) j := by
  have hM : M.Nonempty := by
    by_contra! hh
    simp [hh,hn.ne'] at hd
  obtain ⟨j,hj,h⟩ := pivot M b c hM hk
  let S := M.filter (fun e ↦ Joined M b c (b e) j)
  refine ⟨j,hj,S,filter_subset ..,?_,fun e he ↦ (mem_filter.mp he).2⟩
  apply Nat.le_of_mul_le_mul_left (c := n^2) _ (pow_pos hn _)
  calc
    _ ≤ (d*M.card)*(d*M.card) := Nat.mul_le_mul hd hd
    _ = d^2*M.card^2 := by ring
    _ ≤ d^2*(k*n*n*S.card) := Nat.mul_le_mul_left _ (h.trans (by dsimp only [S]; gcongr))
    _ = _ := by ring

abbrev cost (k d : ℕ) := k*(k*d^2)^2

/-- A genuine anchor mark `z` and actual witnesses for both mixed corners, on a dense
set of original marks. Both pivots are chosen from the original retained data. -/
theorem anchored (M : Finset E) (b : E→U) (c : E→V) {k d n : ℕ} (hn : 0<n) (hk : Cap M b c k)
    (hX : (M.image b).card≤n) (hY : (M.image c).card≤n) (hd : n^2≤d*M.card) :
    ∃ z∈M, ∃ T⊆M, n^2≤cost k d*T.card ∧ ∀ e∈T, Joined M b c (b e) (c z) ∧ Joined M b c (b z) (c e) := by
  obtain ⟨j,hj,S,hS,hs,hjS⟩ := pivot_dense M b c hn hk hX hY hd
  obtain ⟨i,hi,T,hT,ht,hiT⟩ := pivot_dense S c b hn (cap_swap (cap_mono hk hS)) ((card_le_card (image_subset_image hS)).trans hY) ((card_le_card (image_subset_image hS)).trans hX) hs
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
  obtain ⟨z,hz,hbz,rfl⟩ := hjS f hf
  refine ⟨z,hz,T,Subset.trans hT hS,ht,fun e he ↦ ⟨hjS e (hT he),?_⟩⟩
  obtain ⟨t,hst,ht',ht''⟩ := hiT e he
  exact ⟨t,hS hst,ht''.trans hbz.symm,ht'⟩
/-- Proper rectangles: unlike the two successive star products, this output never
uses a coincident anchor. All original endpoints at the four corners are retained
as explicit witnesses. -/
theorem proper (M : Finset E) (b : E→U) (c : E→V) {k d n : ℕ} (hn : 0<n)
    (hlarge : 4*k*cost k d≤n) (hk : Cap M b c k) (hX : (M.image b).card≤n)
    (hY : (M.image c).card≤n) (hd : n^2≤d*M.card) :
    ∃ z∈M, ∃ T⊆M, n^2≤(2*cost k d)*T.card ∧ ∀ e∈T, b e≠b z ∧ c e≠c z ∧
      (∃ f∈M, b f=b e ∧ c f=c z) ∧ ∃ g∈M,b g=b z ∧ c g=c e := by
  classical
  obtain ⟨z,hz,S,hs,H,Hw⟩ := anchored M b c hn hk hX hY hd
  let T := S.filter fun e ↦ b e≠b z ∧ c e≠c z
  let X := M.filter fun e ↦ b e=b z
  let Y := M.filter fun e ↦ c e=c z
  have hx : X.card≤k*n := (degree_to M b c hk (b z) (M.image c) (fun e he _ ↦ mem_image_of_mem _ he)).trans (Nat.mul_le_mul_left _ hY)
  have hy : Y.card≤k*n := (degree_to M c b (cap_swap hk) (c z) (M.image b) (fun e he _ ↦ mem_image_of_mem _ he)).trans (Nat.mul_le_mul_left _ hX)
  have hsub : S⊆(T∪X)∪Y := by
    intro e he; by_cases ha : b e=b z
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hs he,ha⟩))
    by_cases hc : c e=c z
    · exact mem_union_right _ (mem_filter.mpr ⟨hs he,hc⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,ha,hc⟩))
  have hb : S.card≤T.card+2*k*n := by
    have := (card_le_card hsub).trans (card_union_le ..)
    grind [card_union_le T X]
  refine ⟨z,hz,T,Subset.trans (filter_subset ..) hs,?_,fun e he ↦ ?_⟩
  · have hc := Nat.mul_le_mul_right n hlarge
    nlinarith only [H,Nat.mul_le_mul_left (cost k d) hb,hc]
  · obtain ⟨he, hb',hc'⟩ := mem_filter.mp he
    exact ⟨hb',hc', Hw e he⟩

/-- Uniform unary choices of both crossed witnesses, if later formulas must depend
only on one site's record rather than on a triple. -/
theorem select (M : Finset E) (b : E→U) (c : E→V) {k d n : ℕ} (hn : 0<n)
    (hlarge : 4*k*cost k d≤n) (hk : Cap M b c k) (hX : (M.image b).card≤n)
    (hY : (M.image c).card≤n) (hd : n^2≤d*M.card) :
    ∃ z∈M, ∃ T⊆M, n^2≤(2*cost k d)*T.card ∧ ∃ f : U→E, ∃ g : V→E,
      ∀ e∈T, b e≠b z ∧ c e≠c z ∧ (f (b e)∈M ∧ b (f (b e))=b e ∧ c (f (b e))=c z) ∧
        (g (c e)∈M ∧ b (g (c e))=b z ∧ c (g (c e))=c e) := by
  obtain ⟨z,hz,T,ht,h,H⟩ := proper M b c hn hlarge hk hX hY hd
  let f (i : U) := if hi : Joined M b c i (c z) then hi.choose else z
  let g (j : V) := if hj : Joined M b c (b z) j then hj.choose else z
  refine ⟨z,hz,T,ht,h,f,g,fun e he ↦ ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := H e he
  exact ⟨h1,h2,by simpa only [f,dif_pos (show Joined M b c (b e) (c z) from h3)] using h3.choose_spec,by simpa only [g,dif_pos (show Joined M b c (b z) (c e) from h4)] using h4.choose_spec⟩
end Erdos104.AnchorRectangle
