import Submission.Pairing

/-! Keeping all previously paired variables, iterate the low-degree elimination
on a family of simultaneously admissible increments. -/
namespace Erdos431.Cube
noncomputable section
open Finset Function
set_option linter.unusedSectionVars false
variable {J K I ι : Type} [DecidableEq J] [Field K]

/-- Choose one of two copies of each coordinate. -/
def mix (t : Finset J) (k v : J → I) (i : J) := if i ∈ t then v i else k i

def shift (f : I → K) (c : K) (s : Finset J) (h : J → K) (k : J → I) (j : J) :=
  if j ∈ s then h j + c * f (k j) else h j

def corner (f : I → K) (c : K) (s t : Finset J) (x : Space J K I) :=
  shift f c s x.1 (mix t x.2.1 x.2.2)

def alt (α : (J → K) → K) (f : I → K) (c : K) (s : Finset J) (x : Space J K I) :=
  ∑ t ∈ s.powerset, (-1 : K)^#t * α (corner f c s t x)

def affine [Fintype ι] (c : K) (p : ι → K) (i : Vertex ι) : K :=
  c + ∑ j, if i j then p j else 0

variable {s t : Finset J} {j : J} {a b : ℕ}

theorem corner_put (hj : j ∉ s) (f : I → K) (c : K) (t : Finset J) (x : Space J K I)
    (z : K) (y v : I) : corner f c s t (put x j z y v) = update (corner f c s t x) j z := by
  funext i
  by_cases hi : i = j
  · subst i; simp [corner,shift,put,hj]
  · simp [corner,shift,mix,put,hi]

theorem corner_insert (_hj : j ∉ s) (f : I → K) (c : K) (t : Finset J) (x : Space J K I)
    (z : K) (y v : I) : corner f c (insert j s) t (put x j z y v) =
      update (corner f c s t x) j (z + c * f (if j ∈ t then v else y)) := by
  funext i
  by_cases hi : i = j
  · subst i; simp [corner,shift,mix,put]
  · simp [corner,shift,mix,put,hi]

theorem drop_bit (hj : j ∉ s) (f : I → K) (c : K) (t : Finset J) (x : Space J K I) :
    corner f c s (insert j t) x = corner f c s t x := by
  funext i
  by_cases hi : i = j
  · subst i; simp [corner,shift,hj]
  · simp [corner,shift,mix,hi]

def line (α : (J → K) → K) (f : I → K) (c : K) (s : Finset J) (x : Space J K I)
    (j : J) (z : K) := ∑ t ∈ s.powerset, (-1 : K)^#t * α (update (corner f c s t x) j z)

theorem alt_put (hj : j ∉ s) (α : (J → K) → K) (f : I → K) (c : K) (x : Space J K I)
    (z : K) (y v : I) : alt α f c s (put x j z y v) = line α f c s x j z := by
  simp only [alt,line,corner_put hj]

theorem alt_insert (hj : j ∉ s) (α : (J → K) → K) (f : I → K) (c : K) (x : Space J K I)
    (z : K) (y v : I) : alt α f c (insert j s) (put x j z y v) =
      line α f c s x j (z+c*f y) - line α f c s x j (z+c*f v) := by
  unfold alt line
  rw [sum_powerset_insert hj,sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun t ht ↦ ?_
    have hn : j ∉ t := fun h ↦ hj (mem_powerset.mp ht h)
    rw [corner_insert hj,if_neg hn]
  · refine sum_congr rfl fun t ht ↦ ?_
    have hn : j ∉ t := fun h ↦ hj (mem_powerset.mp ht h)
    rw [card_insert_of_notMem hn,pow_succ,corner_insert hj,if_pos (mem_insert_self ..),drop_bit hj]
    ring

variable [Fintype J] [Fintype K] [DecidableEq K]

open Classical in
/-- Every line of the partial function has a vertical list bound. -/
def Lines (V : Finset (J → K)) (α : (J → K) → K) (a : ℕ) :=
  ∀ (j : J) (h : J → K), Vertical {z | update h j z ∈ V} (fun z ↦ α (update h j z)) a

open Classical in
def lineDom (V : Finset (J → K)) (f : I → K) (c : K) (s : Finset J)
    (x : Space J K I) (j : J) : Finset K := {z | ∀ t ⊆ s, update (corner f c s t x) j z ∈ V}

variable {V : Finset (J → K)} {α : (J → K) → K}

theorem Lines.bound (hL : Lines V α a) (f : I → K) (c : K) (s : Finset J)
    (x : Space J K I) (j : J) :
    Vertical (lineDom V f c s x j) (line α f c s x j) (a^(2^#s)) := by
  classical
  intro R _ e he D u hu z hz
  let B (t : Finset J) (y : K) := ∑ i, e i * α (update (corner f c s t x) j (u y i))
  let F (y : K) (t : ↥s.powerset) := (-1:K)^#t.val * B t y
  have hb (t : ↥s.powerset) : Few D (fun y ↦ F y t) (a^(2*Fintype.card R+1)) :=
    (hL j (corner f c s t x) e he D u (fun y hy i ↦ mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp (hu y hy i)).2 t (mem_powerset.mp t.property)⟩) z hz).comp
      (fun w ↦ (-1:K)^#t.val * w)
  have h := few_sum (f := F) hb
  rw [Fintype.card_coe,card_powerset,← pow_mul,mul_comm,pow_mul] at h
  apply h.congr
  intro y hy
  simp only [F, B, line, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_attach s.powerset]
  exact sum_congr rfl fun t _ ↦ mul_left_comm _ _ _

variable [Fintype ι] [DecidableEq ι]

def Corners (V : Finset (J → K)) (f : I → K) (p : Vertex ι → K) (h : J → K) (k : J → I) :=
  ∀ i, ∀ s, shift f (p i) s h k ∈ V

def Family (α : (J → K) → K) (f : I → K) (p : Vertex ι → K)
    (G : (J → K) → (J → I) → Prop) (s : Finset J) (x : Space J K I) :=
  (∀ t ⊆ s, G x.1 (mix t x.2.1 x.2.2)) ∧ Low #s (fun i ↦ alt α f (p i) s x)

variable [Fintype I] [Nonempty I] [NeZero (2:K)]

def cost (m a b n : ℕ) : ℕ := Nat.rec b
  (fun k u ↦ 4*u^2*listBound m (a^(2^k)) (2*u)) n

theorem cost_pos (m : ℕ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) : 0 < cost m a b n := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    change 0 < 4*(cost m a b n)^2 * listBound m (a^(2^n)) (2*cost m a b n)
    unfold listBound; positivity

variable {f : I → K} {p₀ : K} {p : ι → K} {G : (J → K) → (J → I) → Prop}

private theorem get_dom (hj : j ∉ s) {x : Space J K I} {z : K} {y v : I}
    (hc : ∀ h k, G h k → Corners V f (affine p₀ p) h k)
    (hy : Family α f (affine p₀ p) G s (put x j z y v)) (i : Vertex ι) :
    z ∈ lineDom V f (affine p₀ p i) s x j ∧
      z + affine p₀ p i * f y ∈ lineDom V f (affine p₀ p i) s x j := by
  classical
  constructor
  · refine mem_filter.mpr ⟨mem_univ _,fun t ht ↦ ?_⟩
    rw [← corner_put hj _ _ _ _ _ y v]
    exact hc _ _ (hy.1 t ht) i s
  · refine mem_filter.mpr ⟨mem_univ _,fun t ht ↦ ?_⟩
    have hn : j ∉ t := fun h ↦ hj (ht h)
    have he := corner_insert hj f (affine p₀ p i) t x z y v
    rw [if_neg hn] at he
    rw [← he]
    exact hc _ _ (hy.1 t ht) i (insert j s)

private theorem mix_put (t : Finset J) (x : Space J K I) (j : J) (y v : I) :
    mix t (update x.2.1 j y) (update x.2.2 j v) =
    update (mix (t.erase j) x.2.1 x.2.2) j (if j ∈ t then v else y) := by
  funext i
  by_cases hi : i = j
  · subst i; simp [mix]
  · simp [mix,hi]

private theorem extend (hj : j ∉ s) {x : Space J K I} {z : K} {y v w r : I}
    (h : Family α f (affine p₀ p) G s (put x j z y w))
    (h' : Family α f (affine p₀ p) G s (put x j z v r))
    (hl : Low (#s+1) (fun i ↦ line α f (affine p₀ p i) s x j (z+affine p₀ p i*f y) -
      line α f (affine p₀ p i) s x j (z+affine p₀ p i*f v))) :
    Family α f (affine p₀ p) G (insert j s) (put x j z y v) := by
  refine ⟨?_,by simp only [card_insert_of_notMem hj,alt_insert hj]; exact hl⟩
  intro t ht
  have hsub : t.erase j ⊆ s := fun i hi ↦ (mem_insert.mp (ht (mem_erase.mp hi).2)).resolve_left
    (mem_erase.mp hi).1
  have hn := h.1 (t.erase j) hsub
  have hm := h'.1 (t.erase j) hsub
  dsimp only [put] at hn hm ⊢
  rw [mix_put] at hn hm ⊢
  simp only [notMem_erase,if_false,erase_idem] at hn hm
  split <;> assumption

theorem Few.precomp {T : Type} {D : Finset I} {g : K → T}
    (hg : Few (D.image f) g b) : Few D (fun y ↦ g (f y)) b := by
  classical
  unfold Few at *
  rwa [image_image] at hg

/-- All mixed choices are admissible and the final vector has low Boolean degree,
with polynomial reciprocal-density cost at each step. -/
theorem iteration (hL : Lines V α a) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : ∀ h k, G h k → Corners V f (affine p₀ p) h k)
    (hd : Dense (fun x : Space J K I ↦ G x.1 x.2.1) b) (s : Finset J) :
    Dense (Family α f (affine p₀ p) G s) (cost (2^Fintype.card ι) a b #s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he (x : Space J K I) : Family α f (affine p₀ p) G ∅ x = G x.1 x.2.1 := by
      have hm (k v : J → I) : mix ∅ k v = k := by funext i; simp [mix]
      have het (c : K) : alt α f c ∅ x = α x.1 := by
        simp [alt, corner, show ∀ k, shift f c (∅ : Finset J) x.1 k = x.1 by intro k; funext i; simp [shift]]
      simp [Family,hm,het,low_const]
    rw [funext he,card_empty]; exact hd
  | @insert j s hj ih =>
    let m := 2^Fintype.card ι
    let q := cost m a b #s
    have hq : 1 ≤ q := cost_pos m ha hb _
    rw [card_insert_of_notMem hj]
    apply dense_step (T := Finset ι → K) (r := listBound m (a^(2^#s)) (2*q)) j ih
    intro x hx z
    let W := support (choices (Family α f (affine p₀ p) G s) j x)
    let E := choices (Family α f (affine p₀ p) G s) j x z
    let A i := line α f (affine p₀ p i) s x j
    let S i := lineDom V f (affine p₀ p i) s x j
    have hw : W.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
      (Fintype.card_pos.trans_le (show Fintype.card K ≤ 2*q*#W from hx)))
    have hW (u : K) (hu : u ∈ W) : (∀ i, u ∈ S i) ∧ Low #s (fun i ↦ A i u) := by
      obtain ⟨y,hy⟩ := (mem_filter.mp hu).2
      obtain ⟨v,hv⟩ := (mem_filter.mp hy).2
      refine ⟨fun i ↦ (get_dom hj hc hv i).1,?_⟩
      simpa only [alt_put hj] using hv.2
    let X (u : K) (i : Vertex ι) := z + affine p₀ p i * u
    have hX (u : K) (hu : u ∈ E.image f) (i : Vertex ι) : X u i ∈ S i := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
      obtain ⟨v,hv⟩ := (mem_filter.mp hy).2
      exact (get_dom hj hc hv i).2
    have he := elimination (A := A) (S := S) (fun i ↦ hL.bound f (affine p₀ p i) s x j)
      (one_le_pow₀ ha) (show 1 ≤ 2*q by omega) hw hx hW p₀ z p X hX (by intros; rfl)
    let F (u : K) := tests (#s+1) (fun i ↦ A i (X u i))
    refine ⟨fun y ↦ F (f y),Few.precomp he, ?_⟩
    intro y hy v hv eq
    obtain ⟨w,hw⟩ := (mem_filter.mp hy).2
    obtain ⟨r,hr⟩ := (mem_filter.mp hv).2
    exact extend hj hw hr (tests_eq eq)
end
end Erdos431.Cube
