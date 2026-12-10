import Submission.Erdos571.DualCensus

/-! Stitch two routes from `x` to `y` into an indexed closed walk (read the
second route backwards). The cyclic vertex slots omit the duplicate last
entry. Consequently a failure of `compatible` really does give a clash at
*distinct* slots, not merely the two copies of an endpoint. -/
namespace E571Work.Dual
open Finset Function
noncomputable section
open scoped Classical
namespace Census
variable {V M : Type} {k : ℕ}

/-- Traverse the first half forward and the second half backward. -/
def stitch (p q : Route V k) : Route V (k+k) := fun t ↦
  if h : t.val ≤ k then p ⟨t.val, by omega⟩ else q ⟨k+k-t.val, by omega⟩

lemma read_L (p q : Route V k) (i : Fin (k+1)) (t : Fin (k+k+1)) (ht : t.val = i.val) :
    stitch p q t = p i := by
  rw [stitch, dif_pos (show t.val ≤ k by omega)]; exact congrArg p (Fin.ext ht)

lemma read_R (p q : Route V k) (hs : p (Fin.last k) = q (Fin.last k))
    (i : Fin (k+1)) (t : Fin (k+k+1)) (ht : t.val+i.val = k+k) : stitch p q t = q i := by
  by_cases h : t.val ≤ k
  · have he : i = Fin.last k := Fin.ext (by change i.val = k; omega)
    rw [he, read_L p q (Fin.last k) t (by change t.val = k; omega), hs]
  · rw [stitch, dif_neg h]; exact congrArg q (Fin.ext (by change k+k-t.val = i.val; omega))

/-- Positions in the closed walk of a vertex of the left or right route.
The two lifts coincide at the shared endpoints and nowhere else. -/
def loV (hk : 0 < k) (i : Fin (k+1)) : Fin (k+k) := ⟨i.val, by omega⟩
def hiV (hk : 0 < k) (i : Fin (k+1)) : Fin (k+k) :=
  ⟨if i.val = 0 then 0 else k+k-i.val, by split <;> omega⟩

def loE (i : Fin k) : Fin (k+k) := ⟨i.val, by omega⟩
def hiE (i : Fin k) : Fin (k+k) := ⟨k+k-1-i.val, by omega⟩

lemma read_loV (hk : 0 < k) (p q : Route V k) (i : Fin (k+1)) :
    stitch p q (loV hk i).castSucc = p i := read_L p q i _ rfl

lemma read_hiV (hk : 0 < k) (p q : Route V k) (h₀ : p 0 = q 0)
    (hs : p (Fin.last k) = q (Fin.last k)) (i : Fin (k+1)) : stitch p q (hiV hk i).castSucc = q i := by
  by_cases h : i.val = 0
  · have he : i = 0 := Fin.ext h
    subst i; exact (read_L p q 0 _ (by simp [hiV])).trans h₀
  · apply read_R p q hs; simp only [hiV, h, if_false, Fin.val_castSucc]; omega

lemma loV_injective (hk : 0 < k) : Injective (loV hk) := fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := k+k)) h)
lemma hiV_injective (hk : 0 < k) : Injective (hiV hk) := by
  intro i j h; apply Fin.ext; have hh := congrArg Fin.val h
  simp only [hiV] at hh; split_ifs at hh <;> omega

lemma ends_of_loV_eq_hiV (hk : 0 < k) {i j : Fin (k+1)} (h : loV hk i = hiV hk j) :
    (i = 0 ∧ j = 0) ∨ (i = Fin.last k ∧ j = Fin.last k) := by
  have hh := congrArg Fin.val h; simp only [loV, hiV] at hh
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]; split_ifs at hh <;> omega

lemma loE_injective : Injective (@loE k) := fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := k+k)) h)
lemma hiE_injective : Injective (@hiE k) := by
  intro i j h; apply Fin.ext; have hh := congrArg Fin.val h; simp only [hiE] at hh; omega
lemma loE_ne_hiE (i j : Fin k) : loE i ≠ hiE j := by
  intro h; have hh := congrArg Fin.val h; simp only [loE,hiE] at hh; omega

lemma read_loE (p q : Route V k) (i : Fin k) :
    stitch p q (loE i).castSucc = p i.castSucc ∧ stitch p q (loE i).succ = p i.succ :=
  ⟨read_L p q _ _ rfl, read_L p q _ _ rfl⟩
lemma read_hiE (p q : Route V k) (hs : p (Fin.last k) = q (Fin.last k)) (i : Fin k) :
    stitch p q (hiE i).castSucc = q i.succ ∧ stitch p q (hiE i).succ = q i.castSucc :=
  ⟨read_R p q hs _ _ (by change k+k-1-i.val+(i.val+1) = k+k; omega),
   read_R p q hs _ _ (by change k+k-1-i.val+1+i.val = k+k; omega)⟩

variable (H : Host V M)
lemma lab_loE (p q : Route V k) (i : Fin k) : lab H (stitch p q) (loE i) = lab H p i := by
  simp only [lab, (read_loE p q i).1, (read_loE p q i).2]
lemma lab_hiE (p q : Route V k) (hs : p (Fin.last k) = q (Fin.last k)) (i : Fin k) :
    lab H (stitch p q) (hiE i) = lab H q i := by
  simp only [lab, (read_hiE p q hs i).1, (read_hiE p q hs i).2]; apply H.symm

lemma stitch_adj (p q : Route V k) (hs : p (Fin.last k) = q (Fin.last k))
    (hp : adjRoute H p) (hq : adjRoute H q) : adjRoute H (stitch p q) := by
  intro t; by_cases ht : t.val < k
  · let i : Fin k := ⟨t.val, ht⟩
    have he : t = loE i := Fin.ext rfl
    rw [he, (read_loE p q i).1, (read_loE p q i).2]; exact hp i
  · let i : Fin k := ⟨k+k-1-t.val, by omega⟩
    have he : t = hiE i := Fin.ext (by dsimp [hiE,i]; omega)
    rw [he, (read_hiE p q hs i).1, (read_hiE p q hs i).2]; exact (hq i).symm

/-- A clash at two distinct cyclic slots, canonically ordered. -/
def Collision {n : ℕ} (r : Route V n) : Prop := ∃ i j : Fin n, i < j ∧
  (r i.castSucc = r j.castSucc ∨ ∃ c, c ∈ lab H r i ∧ c ∈ lab H r j)

lemma collision_of_incompatible (hk : 0 < k) (p q : Route V k) (h₀ : p 0 = q 0)
    (hs : p (Fin.last k) = q (Fin.last k)) (hp : adjRoute H p) (hq : adjRoute H q)
    (hbad : ¬compatible H p q) : Collision H (stitch p q) := by
  let r := stitch p q
  by_contra hn
  have good {i j : Fin (k+k)} (hij : i < j) :
      r i.castSucc ≠ r j.castSucc ∧ Disjoint (lab H r i) (lab H r j) :=
    ⟨fun h ↦ hn ⟨i,j,hij,.inl h⟩, disjoint_left.mpr fun _ hc hd ↦ hn ⟨i,j,hij,.inr ⟨_,hc,hd⟩⟩⟩
  have hV : Injective (fun i : Fin (k+k) ↦ r i.castSucc) := by
    intro i j he; by_contra h; rcases lt_or_gt_of_ne h with h|h
    · exact (good h).1 he
    · exact (good h).1 he.symm
  have hE : Pairwise (fun i j ↦ Disjoint (lab H r i) (lab H r j)) := by
    intro i j h; rcases lt_or_gt_of_ne h with h|h
    · exact (good h).2
    · exact (good h).2.symm
  apply hbad
  refine ⟨⟨hp, ?_, ?_⟩, ⟨hq, ?_, ?_⟩, ?_, ?_⟩
  · intro i j he; apply loV_injective hk; apply hV; exact (read_loV hk p q i).trans (he.trans (read_loV hk p q j).symm)
  · intro i j hij; simpa only [r, lab_loE] using hE (loE_injective.ne hij)
  · intro i j he; apply hiV_injective hk; apply hV
    exact (read_hiV hk p q h₀ hs i).trans (he.trans (read_hiV hk p q h₀ hs j).symm)
  · intro i j hij; simpa only [r, lab_hiE H p q hs] using hE (hiE_injective.ne hij)
  · intro i j he; apply ends_of_loV_eq_hiV hk; apply hV
    exact (read_loV hk p q i).trans (he.trans (read_hiV hk p q h₀ hs j).symm)
  · intro i j; simpa only [r, lab_loE, lab_hiE H p q hs] using hE (loE_ne_hiE i j)

variable [Fintype V]
lemma mem_routes_iff {n : ℕ} {x y : V} {p : Route V n} :
    p ∈ routes H n x y ↔ adjRoute H p ∧ p 0 = x ∧ p (Fin.last n) = y := by
  unfold routes; rw [mem_filter]; simp only [mem_univ, true_and]

/-- Closed routes with at least one witnessed clash. -/
def defective (n : ℕ) (x : V) : Finset (Route V n) := (routes H n x x).filter (Collision H)

def mid (k : ℕ) : Fin (k+k+1) := ⟨k, by omega⟩

lemma badPairs_le_fibre (hk : 0 < k) (x y : V) : badPairs H k x y ≤
    (((defective H (k+k) x).filter (fun r ↦ r (mid k) = y)).card : ℝ) := by
  unfold badPairs
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun pq ↦ stitch pq.1 pq.2)
  · intro pq hpq
    rcases mem_filter.mp hpq with ⟨ht,hbad⟩
    rcases mem_product.mp ht with ⟨ha,hb⟩
    obtain ⟨hp,hp₀,hp₁⟩ := (mem_routes_iff H).mp ha
    obtain ⟨hq,hq₀,hq₁⟩ := (mem_routes_iff H).mp hb
    have hs := hp₁.trans hq₁.symm
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_routes_iff H).mpr ⟨stitch_adj H _ _ hs hp hq,
      (read_L _ _ 0 0 rfl).trans hp₀, (read_R _ _ hs 0 (Fin.last _) (by simp)).trans hq₀⟩,
      collision_of_incompatible H hk _ _ (hp₀.trans hq₀.symm) hs hp hq hbad⟩,
      (read_L _ _ (Fin.last k) (mid k) rfl).trans hp₁⟩
  · intro a ha b hb he
    have ends (t : Route V k × Route V k) (ht : t ∈ ((routes H k x y) ×ˢ (routes H k x y)).filter
        (fun pq ↦ ¬ compatible H pq.1 pq.2)) : t.1 (Fin.last k) = t.2 (Fin.last k) := by
      have hm := mem_product.mp (mem_filter.mp ht).1
      exact ((mem_routes_iff H).mp hm.1).2.2.trans ((mem_routes_iff H).mp hm.2).2.2.symm
    apply Prod.ext <;> funext i
    · let t : Fin (k+k+1) := ⟨i.val, by omega⟩
      exact (read_L _ _ i t rfl).symm.trans ((congrFun he t).trans (read_L _ _ i t rfl))
    · let t : Fin (k+k+1) := ⟨k+k-i.val, by omega⟩
      have ht : t.val+i.val = k+k := by dsimp [t]; omega
      exact (read_R _ _ (ends a ha) i t ht).symm.trans ((congrFun he t).trans (read_R _ _ (ends b hb) i t ht))

/-- Summing the midpoint fibres does not overcount: the midpoint is read
from the stitched tuple, not freely chosen. -/
lemma totalBad_le_defective (hk : 0 < k) : TotalBad H k ≤ ∑ x, ((defective H (k+k) x).card : ℝ) := by
  unfold TotalBad; apply sum_le_sum; intro x _
  apply (sum_le_sum (s := univ) (fun y _ ↦ badPairs_le_fibre H hk x y)).trans_eq
  have hf := sum_card_fiberwise_eq_card_filter (defective H (k+k) x) univ (fun r ↦ r (mid k))
  simp only [mem_univ, filter_true] at hf
  exact_mod_cast hf

end Census
end
end E571Work.Dual
