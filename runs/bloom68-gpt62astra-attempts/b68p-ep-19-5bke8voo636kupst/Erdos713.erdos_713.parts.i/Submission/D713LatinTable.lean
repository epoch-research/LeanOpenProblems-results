import Submission.D713LatinMetric

/-! Partial Latin tables and the three averaged tests obtained from their
ordered intercalates. Row and column completions agree on filled cells only. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Latin
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

/-- A relation functional in each of the three pairs; no totality requirement. -/
structure PartialLatin (T : X → X → X → Prop) : Prop where
  symbol : ∀ {r c s t}, T r c s → T r c t → s = t
  column : ∀ {r c d s}, T r c s → T r d s → c = d
  row : ∀ {r u c s}, T r c s → T u c s → r = u

/-- The orientations are counted by the first row, second row and first column,
not by tuples also carrying witnesses. -/
def IsIntercalate (T : X → X → X → Prop) (r u c : X) : Prop :=
  ∃ d s t, u ≠ r ∧ d ≠ c ∧ t ≠ s ∧ T r c s ∧ T u d s ∧ T r d t ∧ T u c t

variable [Fintype X]

def intercalates (T : X → X → X → Prop) : Finset (X × X × X) :=
  univ.filter fun a ↦ IsIntercalate T a.1 a.2.1 a.2.2

@[simp] theorem mem_intercalates (T : X → X → X → Prop) (a : X × X × X) :
    a ∈ intercalates T ↔ IsIntercalate T a.1 a.2.1 a.2.2 := by simp [intercalates]

def deficit (T : X → X → X → Prop) : ℝ :=
  avg fun r ↦ avg fun u ↦ avg fun c ↦ bit (¬ IsIntercalate T r u c)

theorem deficit_nn (T : X → X → X → Prop) : 0 ≤ deficit T :=
  avg_nn fun _ ↦ avg_nn fun _ ↦ avg_nn fun _ ↦ bit_nn _

private theorem avg_pair {Y : Type*} [Fintype Y] (f : X × Y → ℝ) :
    avg f = avg (fun x ↦ avg (fun y ↦ f (x,y))) := by
  simpa only [avg,univ_product_univ] using expect_product (univ : Finset X) (univ : Finset Y) f

/-- Exact bridge from the nested failure probability to the cardinality ratio. -/
theorem deficit_eq [Nonempty X] (T : X → X → X → Prop) :
    deficit T = 1 - ((intercalates T).card : ℝ) / (Fintype.card X : ℝ)^3 := by
  let P (a : X × X × X) := IsIntercalate T a.1 a.2.1 a.2.2
  have hd : deficit T = avg (fun a ↦ bit (¬ P a)) := by
    rw [avg_pair]; simp only [avg_pair (X := X) (Y := X), deficit, P]
  have h : avg (fun a ↦ bit (P a)) + avg (fun a ↦ bit (¬ P a)) = 1 := by
    rw [← avg_add]; have hp (a) : bit (P a) + bit (¬P a) = 1 := by by_cases hh : P a <;> simp [hh]
    simp [hp]
  have hc := card_avg_bit P
  have npos : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  change _ * _ = ((intercalates T).card:ℝ) at hc
  simp only [Fintype.card_prod,Nat.cast_mul] at hc
  rw [hd]; field_simp; nlinarith only [hc,congrArg (fun z : ℝ ↦ z*(Fintype.card X:ℝ)^3) h]

/-- Simultaneous (independent) completions in both directions. -/
theorem PartialLatin.complete {T : X → X → X → Prop} (L : PartialLatin T) :
    ∃ g p : X → Equiv.Perm X, ∀ i x s, T i x s → g i x = s ∧ p x i = s := by
  have rowext (i : X) : ∃ σ : Equiv.Perm X, ∀ x s, T i x s → σ x = s := by
    let A := {a : X × X // T i a.1 a.2}
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun a : A ↦ a.val.1) (fun a : A ↦ a.val.2)
      (by rintro ⟨⟨x,s⟩,hx⟩ ⟨⟨y,t⟩,hy⟩ (h : x = y); subst y; exact Subtype.ext (Prod.ext rfl (L.symbol hx hy)))
      (by rintro ⟨⟨x,s⟩,hx⟩ ⟨⟨y,t⟩,hy⟩ (h : s = t); subst t; exact Subtype.ext (Prod.ext (L.column hx hy) rfl))
    exact ⟨σ,fun x s h ↦ hσ ⟨(x,s),h⟩⟩
  have colext (x : X) : ∃ σ : Equiv.Perm X, ∀ i s, T i x s → σ i = s := by
    let A := {a : X × X // T a.1 x a.2}
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun a : A ↦ a.val.1) (fun a : A ↦ a.val.2)
      (by rintro ⟨⟨i,s⟩,hi⟩ ⟨⟨j,t⟩,hj⟩ (h : i = j); subst j; exact Subtype.ext (Prod.ext rfl (L.symbol hi hj)))
      (by rintro ⟨⟨i,s⟩,hi⟩ ⟨⟨j,t⟩,hj⟩ (h : s = t); subst t; exact Subtype.ext (Prod.ext (L.row hi hj) rfl))
    exact ⟨σ,fun i s h ↦ hσ ⟨(i,s),h⟩⟩
  choose g hg using rowext; choose p hp using colext
  exact ⟨g,p,fun i x s h ↦ ⟨hg _ _ _ h,hp _ _ _ h⟩⟩

/-- After choosing a reference row, `p x` is the bijective completion of the
normalized column at `x`; these are not assumptions about a Latin completion. -/
structure Tests (f p : X → Equiv.Perm X) (δ : ℝ) : Prop where
  match_col : avg (fun i ↦ avg (fun x ↦ err (f i x) (p x i))) ≤ δ
  invol : avg (fun i ↦ hd (f i)⁻¹ (f i)) ≤ δ
  commute : avg (fun i ↦ avg (fun j ↦ hd (f i * f j) (f j * f i))) ≤ 3*δ

theorem PartialLatin.tests [Nonempty X] {T : X → X → X → Prop} (L : PartialLatin T) :
    ∃ f p : X → Equiv.Perm X, Tests f p (deficit T) := by
  obtain ⟨g,c,h⟩ := L.complete
  let q (i j : X) := (g j)⁻¹ * g i
  let d (i j : X) := hd (q i j)⁻¹ (q i j)
  let m (i x : X) := err (g i x) (c x i)
  let bad (i j x : X) := bit (¬ IsIntercalate T i j x)
  have hp (i j x : X) : err ((q i j * q i j) x) x ≤ bad i j x ∧ m i x ≤ bad i j x := by
    by_cases H : IsIntercalate T i j x
    · obtain ⟨y,s,t,_,_,_,h1,h2,h3,h4⟩ := H
      have hq (a b : X) (hab : g i a = g j b) : q i j a = b := by simp [q,Equiv.Perm.mul_apply,hab]
      have hxy := hq x y ((h _ _ _ h1).1.trans (h _ _ _ h2).1.symm)
      have hyx := hq y x ((h _ _ _ h3).1.trans (h _ _ _ h4).1.symm)
      simp [Equiv.Perm.mul_apply,hxy,hyx,m,(h _ _ _ h1).1,(h _ _ _ h1).2,bad,bit_nn]
    · simp only [bad,m,err,bit]; split_ifs <;> norm_num
  have dh (i j : X) : d i j ≤ avg (bad i j) := by
    change hd (q i j)⁻¹ (q i j) ≤ _; rw [← hd_right _ _ (q i j),inv_mul_cancel,hd_symm]
    exact avg_mono fun x ↦ (hp i j x).1
  have hd' : avg (fun i ↦ avg (d i)) ≤ deficit T := avg_mono fun i ↦ avg_mono (dh i)
  have hm : avg (fun i ↦ avg (m i)) ≤ deficit T := by
    apply avg_mono; intro i
    have hh := avg_mono fun j ↦ avg_mono fun x ↦ (hp i j x).2
    simpa only [avg_const] using hh
  obtain ⟨r,hr⟩ := exists_le_avg fun j ↦ avg (fun i ↦ d i j)
  rw [← avg_swap d] at hr
  let f (i : X) := (g r)⁻¹ * g i
  let p (x : X) := (g r)⁻¹ * c x
  have hdif (i j : X) : (f j)⁻¹ * f i = q i j := by simp [f,q,mul_assoc]
  have invd (i : X) : hd (f i)⁻¹ (f i) = d i r := rfl
  refine ⟨f,p,?_,(hr.trans hd'),?_⟩
  · simpa only [f,p,Equiv.Perm.mul_apply,err_perm,m] using hm
  · have pt (i j : X) : hd (f i * f j) (f j * f i) ≤ d i r + d i j + d j r := by
      have hab : (f i)⁻¹ * f j = (q i j)⁻¹ := by rw [← hdif]; simp
      have h1 := hd_tri (f i * f j) ((f i)⁻¹ * f j) ((f j)⁻¹ * f i)
      have h2 := hd_tri (f i * f j) ((f j)⁻¹ * f i) (f j * f i)
      rw [hd_right,hd_symm (f i),invd,hab,hdif] at h1
      rw [hd_right,invd,hdif] at h2
      dsimp only [d]; dsimp only [d] at h1 h2; linarith only [h1,h2]
    have hh := avg_mono fun i ↦ avg_mono (pt i)
    simp only [avg_add,avg_const] at hh
    linarith only [hh,hr,hd']

end
end D713.Latin
