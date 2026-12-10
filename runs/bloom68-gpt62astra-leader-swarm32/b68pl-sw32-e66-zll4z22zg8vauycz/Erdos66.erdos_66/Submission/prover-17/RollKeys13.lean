import Submission.Base
import Submission.NearKeys13

/-! # Cardinalities of literal mask keys and their near neighbors -/

open Finset
open scoped BigOperators

namespace Erdos66.Roll

variable (M : Model)

/-- Capacity of the literal tag component of a full key: the two buffer words and one hue at
every active factor. -/
def Model.tagCap (t : ℕ) : ℕ := ∏ c ∈ M.wall t, (M.b c)^2 * M.palette c

private def tagChoices (M : Model) : List ℕ → Finset (List (ℕ × ℕ × ℕ))
  | [] => {[]}
  | c :: cs =>
    ((range (M.b c) ×ˢ (range (M.b c) ×ˢ range (M.palette c))) ×ˢ tagChoices M cs).image
      (fun z ↦ z.1 :: z.2)

private lemma mem_tags (t a) (cs : List ℕ) : cs.map (fun c ↦ M.tag t c a) ∈ tagChoices M cs := by
  induction cs with
  | nil => simp [tagChoices]
  | cons c cs ih =>
    apply Finset.mem_image.mpr
    refine ⟨(M.tag t c a,cs.map fun c ↦ M.tag t c a),?_,rfl⟩
    simpa [Model.tag,Model.buf₀,Model.buf₁,Nat.mod_lt _ (M.b_pos c), M.hue_lt] using ih

private lemma card_tagChoices_le (cs : List ℕ) :
    (tagChoices M cs).card ≤ (cs.map (fun c ↦ M.b c^2 * M.palette c)).prod := by
  induction cs with
  | nil => simp [tagChoices]
  | cons c cs ih =>
    calc (tagChoices M (c::cs)).card ≤ _ := Finset.card_image_le
         _ ≤ _ := by simpa [sq,mul_assoc] using
            Nat.mul_le_mul_left (M.b c * (M.b c * M.palette c)) ih

/-- The finite set of all permitted full tag words at epoch `t`. -/
def Model.tagMenu (t : ℕ) := tagChoices M (List.range' (M.left t) (t-M.left t))

lemma Model.keyTag_mem (t a) : (M.key t a).tags ∈ M.tagMenu t := mem_tags M t a _

lemma Model.card_tagMenu (t) : (M.tagMenu t).card ≤ M.tagCap t := by
  simpa [Model.tagMenu,Model.tagCap,Model.wall,← List.prod_toFinset _ (List.nodup_range' (s := M.left t) (n := t-M.left t)),
    List.toFinset_range'_1,Nat.add_sub_of_le (M.left_le t)] using
    card_tagChoices_le M (List.range' (M.left t) (t-M.left t))

private noncomputable def keyCode (t : ℕ) (u : Key) : M.tagMenu t :=
    if h : u.tags ∈ M.tagMenu t then ⟨u.tags,h⟩ else ⟨(M.key t 0).tags,M.keyTag_mem t 0⟩

private lemma keyCode_spec {u : Key} {t a} (h : M.key t a = u) : ↑(keyCode M t u) = u.tags := by
  subst u; simp [keyCode,Model.keyTag_mem]

private lemma key_eq_of_code {t} {i j : Key} (hi : ∃ x, M.key t x = i) (hj : ∃ y, M.key t y = j)
    (hlo : i.lo = j.lo) (hhi : i.hi=j.hi) (hcode : keyCode M t i = keyCode M t j) : i=j := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  have htag : i.tags=j.tags := (keyCode_spec M hx).symm.trans ((congrArg Subtype.val hcode).trans (keyCode_spec M hy))
  have ht : i.t=j.t := by rw [← hx,← hy]; rfl
  cases i; cases j; simp_all

private lemma Upos : ∀ t, 0<M.U t
  | 0 => M.seed_pos
  | t+1 => Nat.mul_pos (Upos t) (pow_pos (Nat.mul_pos (M.b_pos t) (M.prime_p t).pos) _)

/-- One side's entire finite vertex list for an `n`-target graph at any fixed stage. -/
lemma Model.card_keys_le {t N : ℕ} {keys : Finset Key}
    (hkeys : ∀ i ∈ keys, ∃ x ≤ N, M.key t x = i) :
    keys.card ≤ M.L t * (N / M.U t + 1) * M.tagCap t := by
  refine (Erdos66.NearKeys.cardinal_total keys Key.lo Key.hi (keyCode M t)
    (fun a ha b hb hlo hhi hc ↦ key_eq_of_code M (by obtain ⟨x,_,h⟩ := hkeys a ha; exact ⟨x,h⟩)
      (by obtain ⟨x,_,h⟩ := hkeys b hb; exact ⟨x,h⟩) hlo hhi hc)
    (M.L t) (M.U t) N (Upos M _) (fun i hi ↦ ?_)).trans ?_
  · obtain ⟨a,han,rfl⟩ := hkeys i hi
    exact ⟨a,han,rfl,rfl⟩
  · simpa only [Fintype.card_coe] using Nat.mul_le_mul_left (M.L t * (N/M.U t+1)) (M.card_tagMenu t)

/-- The tagged compatible address bound in the direction from `t` to `s`. `D` can be any
common divisor of the inactive prefixes, normally their smaller member. -/
def Model.nearDegree (t s D : ℕ) : ℕ := (M.L s / D) * (M.U t / M.U s + 2) * M.tagCap s

private lemma witness_of_mem {n t s} {j i : Key} {E : Finset (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 + e.2 = n) (h : M.edges t s E i j ≠ 0) :
    ∃ x y, x+y=n ∧ M.key t x = i ∧ M.key s y = j := by
  classical
  obtain ⟨⟨x,y⟩,hxy⟩ := Finset.card_ne_zero.mp h
  obtain ⟨he,hi,hj⟩ := Finset.mem_filter.mp hxy
  exact ⟨x,y,hE (x,y) he,hi,hj⟩

/-- All edges meeting one left key have their right neighbors in a set of controlled size,
without using any collision bound on the charts. -/
lemma Model.card_right_neighbors_le {t s D n} (E : Finset (ℕ × ℕ)) (i : Key)
    (right : Finset Key) (hD : D ∣ M.L t) (hD' : D ∣ M.L s) (hE : ∀ e ∈ E, e.1 + e.2 = n) :
    (right.filter fun j ↦ M.edges t s E i j ≠ 0).card ≤ M.nearDegree t s D := by
  classical
  let S := right.filter fun j ↦ M.edges t s E i j ≠ 0
  have hw (j) (hj : j ∈ S) := witness_of_mem M hE (Finset.mem_filter.mp hj).2
  refine (Erdos66.NearKeys.cardinal_neighbors S Key.lo Key.hi (keyCode M s)
    (fun a ha b hb hlo hhi hc ↦ key_eq_of_code M (by obtain ⟨_,y,_,_,h⟩ := hw a ha; exact ⟨y,h⟩)
      (by obtain ⟨_,y,_,_,h⟩ := hw b hb; exact ⟨y,h⟩) hlo hhi hc)
    (M.L t) (M.U t) (M.L s) (M.U s) D n i.lo i.hi (Upos M _) (Upos M _) (Upos M _)
    hD hD' (fun j hj ↦ ?_)).trans ?_
  · obtain ⟨x,y,hxy,hi,hj⟩ := hw j hj
    exact ⟨x,y,hxy,congrArg Key.lo hi,congrArg Key.hi hi,(congrArg Key.lo hj).symm,(congrArg Key.hi hj).symm⟩
  · simpa only [Model.nearDegree, Fintype.card_coe] using
      Nat.mul_le_mul_left (M.L s / D * (M.U t/M.U s+2)) (M.card_tagMenu s)

/-- The analogous left-neighbor list for a fixed right key. -/
lemma Model.card_left_neighbors_le {t s D n} (E : Finset (ℕ × ℕ)) (j : Key)
    (left : Finset Key) (hD : D ∣ M.L t) (hD' : D ∣ M.L s) (hE : ∀ e ∈ E, e.1 + e.2 = n) :
    (left.filter fun i ↦ M.edges t s E i j ≠ 0).card ≤ M.nearDegree s t D := by
  classical
  let S := left.filter fun i ↦ M.edges t s E i j ≠ 0
  have hw (i) (hi : i ∈ S) := witness_of_mem M hE (Finset.mem_filter.mp hi).2
  refine (Erdos66.NearKeys.cardinal_neighbors S Key.lo Key.hi (keyCode M t)
    (fun a ha b hb hlo hhi hc ↦ key_eq_of_code M (by obtain ⟨x,_,_,h,_⟩ := hw a ha; exact ⟨x,h⟩)
      (by obtain ⟨x,_,_,h,_⟩ := hw b hb; exact ⟨x,h⟩) hlo hhi hc)
    (M.L s) (M.U s) (M.L t) (M.U t) D n j.lo j.hi (Upos M _) (Upos M _) (Upos M _)
    hD' hD (fun i hi ↦ ?_)).trans ?_
  · obtain ⟨x,y,hxy,hi,hj⟩ := hw i hi
    exact ⟨y,x,(Nat.add_comm ..).trans hxy,congrArg Key.lo hj,congrArg Key.hi hj,(congrArg Key.lo hi).symm,(congrArg Key.hi hi).symm⟩
  · simpa only [Model.nearDegree, Fintype.card_coe] using
      Nat.mul_le_mul_left (M.L t / D * (M.U s/M.U t+2)) (M.card_tagMenu t)

private lemma weighted_supp_bound {κ : Type*} (pool : Finset κ) (weight : κ → ℕ)
    (rate : κ → ℝ) {bound : ℕ} {p W : ℝ} (hp : 0 ≤ p) (hW : 0 ≤ W)
    (hcard : (pool.filter (fun j ↦ weight j ≠ 0)).card ≤ bound)
    (hw : ∀ j ∈ pool, weight j ≠ 0 → (weight j : ℝ) ≤ W)
    (hr : ∀ j ∈ pool, weight j ≠ 0 → rate j ≤ p) :
    ∑ j ∈ pool, rate j * weight j ≤ (bound : ℝ) * (p * W) := by
  classical
  let S := pool.filter fun j ↦ weight j ≠ 0
  calc ∑ j ∈ pool, rate j * weight j = ∑ j ∈ S, rate j * weight j := by
        apply (Finset.sum_filter_of_ne _).symm
        intro j _ hj
        contrapose! hj; simp [hj]
       _ ≤ ∑ _ ∈ S, p * W := by
         apply Finset.sum_le_sum
         intro j hj
         obtain ⟨hmem, hz⟩ := Finset.mem_filter.mp hj
         exact (mul_le_mul_of_nonneg_right (hr j hmem hz) (by positivity)).trans
           (mul_le_mul_of_nonneg_left (hw j hmem hz) hp)
       _ = (S.card : ℝ) * (p * W) := by simp
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hp hW)

/-- Conditional mean on the right endpoint of a fixed vertex. Only realized neighbors
need satisfy the supplied per-epoch rate and brick bound. -/
lemma Model.weighted_row_le {t s D n} (E : Finset (ℕ × ℕ)) (i : Key)
    (right : Finset Key) (rate : Key → ℝ) (hD : D ∣ M.L t) (hD' : D ∣ M.L s)
    (hE : ∀ e ∈ E, e.1 + e.2 = n) {p W : ℝ} (hp : 0 ≤ p) (hW : 0 ≤ W)
    (hw : ∀ j ∈ right, M.edges t s E i j ≠ 0 → (M.edges t s E i j : ℝ) ≤ W)
    (hr : ∀ j ∈ right, M.edges t s E i j ≠ 0 → rate j ≤ p) :
    ∑ j ∈ right, rate j * M.edges t s E i j ≤ (M.nearDegree t s D : ℝ) * (p * W) :=
  weighted_supp_bound right _ rate hp hW (M.card_right_neighbors_le E i right hD hD' hE) hw hr

/-- Conditional mean on the left endpoint of a fixed vertex (the column sum). -/
lemma Model.weighted_col_le {t s D n} (E : Finset (ℕ × ℕ)) (j : Key)
    (left : Finset Key) (rate : Key → ℝ) (hD : D ∣ M.L t) (hD' : D ∣ M.L s)
    (hE : ∀ e ∈ E, e.1 + e.2 = n) {p W : ℝ} (hp : 0 ≤ p) (hW : 0 ≤ W)
    (hw : ∀ i ∈ left, M.edges t s E i j ≠ 0 → (M.edges t s E i j : ℝ) ≤ W)
    (hr : ∀ i ∈ left, M.edges t s E i j ≠ 0 → rate i ≤ p) :
    ∑ i ∈ left, rate i * M.edges t s E i j ≤ (M.nearDegree s t D : ℝ) * (p * W) :=
  weighted_supp_bound left _ rate hp hW (M.card_left_neighbors_le E j left hD hD' hE) hw hr

end Erdos66.Roll

#print axioms Erdos66.Roll.Model.card_keys_le
#print axioms Erdos66.Roll.Model.weighted_row_le
#print axioms Erdos66.Roll.Model.weighted_col_le
