import Submission.Tilt
import Submission.Sampling

/-!
# The grouped trial

A group labelling is padded with extra pilot keys so that the common-neighbour
sets on the row side are obtained from tuples of one fixed length `d`.
-/

noncomputable section
namespace Erdos181
open Finset Function Law

/-- Keys and scopes for an incidence system. -/
structure Grouping (A I : Type) (n d : ℕ) where
  key : A → I
  nbr : A → Fin n ↪ A
  keys : A → Fin d ↪ I
  touches : ∀ v j, ∃ i, keys (nbr v j) i = key v

namespace Grouping
variable {A I X Y : Type} [Fintype X] [Fintype Y] {n d : ℕ}
    (g : Grouping A I n d) (μ : Law X) (R : X → Y → Prop)

/-- Event whose conditional distribution supplies a row. -/
def predicate (a : A) (z : I → Y) (s : Finset (Fin d)) (x : X) :=
  ∀ i ∈ s, R x (z (g.keys a i))

/-- Use the whole prior when the list has very small mass. -/
def sample (α : ℝ) (a : A) (z : I → Y) : Law X :=
  if α ≤ μ.P (g.predicate R a z univ) then μ.restrict (g.predicate R a z univ) else μ

def scheme (α h : ℝ) (π : Law Y) : Trial A I X Y n where
  key := g.key
  nbr := g.nbr
  scope a := univ.map (g.keys a)
  prior := π
  row := g.sample μ R α
  local_row := by
    intro a z z' he
    have he' : g.predicate R a z univ = g.predicate R a z' univ := by
      ext x
      exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
        rw [he _ (mem_map.mpr ⟨i,hi,rfl⟩)]
    simp only [sample, he']
  rel := R
  h := h

variable {α θ h r : ℝ}


omit [Fintype Y] in
lemma sample_mass (hα : 0 < α) (ha : α ≤ 1) (hr : ∀ x, μ.mass x ≤ r)
    (a : A) (z : I → Y) (x : X) : (g.sample μ R α a z).mass x ≤ r / α := by
  rw [le_div_iff₀ hα, mul_comm]
  unfold sample
  split
  · exact (restrict_upper ‹_› x).trans (hr x)
  · exact (mul_le_of_le_one_left (nonneg _ _) ha).trans (hr x)

/-- All row tests at a column site have passed. -/
def ok (α θ : ℝ) (v : A) (z : I → Y) :=
  ∀ j, sound μ R α θ (z ∘ g.keys (g.nbr v j))

lemma prob_ok [Fintype I] [DecidableEq I] (π : Law Y) {ε : ℝ}
    (hp : (π.iid d).P (fun z ↦ ¬sound μ R α θ z) ≤ ε) (v : A) :
    (g.scheme μ R α h π).pilots.P (fun z ↦ ¬g.ok μ R α θ v z) ≤ n * ε := by
  let p (j : Fin n) (z : I → Y) := ¬ sound μ R α θ (z ∘ g.keys (g.nbr v j))
  let M := (g.scheme μ R α h π).pilots
  have he : ∀ j, M.P (p j) ≤ ε := fun j ↦ (P_restrict (fun _ ↦ π)
    (g.keys (g.nbr v j)) (fun z ↦ ¬sound μ R α θ z)).le.trans hp
  calc
    _ = M.P (fun z ↦ ∃ j ∈ univ, p j z) := P_congr fun _ ↦ by simp [ok,p]
    _ ≤ _ := (P_exists M univ p).trans <| (sum_le_sum (fun j _ ↦ he j)).trans_eq (by simp)

variable [DecidableEq I]

/-- The distinguished position of the key within its neighbour's tuple. -/
def pos (v : A) (j : Fin n) := Classical.choose (g.touches v j)
omit [DecidableEq I] in
lemma pos_spec (v : A) (j : Fin n) : g.keys (g.nbr v j) (g.pos v j) = g.key v :=
  Classical.choose_spec (g.touches v j)

/-- The common-neighbour event with one key omitted. -/
def reduced (v : A) (j : Fin n) (z : I → Y) :=
  g.predicate R (g.nbr v j) z (univ.erase (g.pos v j))

def ref (v : A) (z : I → Y) := pi fun j ↦ μ.restrict (g.reduced R v j z)

omit [Fintype X] [Fintype Y] in
lemma reduced_update (v : A) (j : Fin n) (z : I → Y) (y : Y) :
    g.reduced R v j (update z (g.key v) y) = g.reduced R v j z := by
  ext x
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  have hn : g.keys (g.nbr v j) i ≠ g.key v := by
    rw [← g.pos_spec v j]
    exact (g.keys _).injective.ne (mem_erase.mp hi).1
  rw [update_of_ne hn]

lemma ratio {p q : X → Prop} (hθ : 0 < θ) (hp : 0 < μ.P p)
    (hle : ∀ x, p x → q x) (hb : θ * μ.P q ≤ μ.P p) (x : X) :
    (μ.restrict p).mass x ≤ θ⁻¹ * (μ.restrict q).mass x := by
  rw [le_inv_mul_iff₀ hθ]
  have hq := hp.trans_le (P_mono hle)
  apply le_of_mul_le_mul_left _ hq
  calc
    _ = (θ * μ.P q) * (μ.restrict p).mass x := by ring
    _ ≤ μ.P p * (μ.restrict p).mass x := mul_le_mul_of_nonneg_right hb (nonneg _ _)
    _ ≤ _ := by
      rw [restrict_mul, restrict_mul]
      exact mul_le_mul_of_nonneg_left (ind_le (hle x)) (μ.nonneg _)

lemma view_bound (π : Law Y) (hα : 0 < α) (hθ : 0 < θ) (v : A) (z : I → Y) (y : Y)
    (ho : g.ok μ R α θ v (update z (g.key v) y)) (x : Fin n → X) :
    ((g.scheme μ R α h π).view v z y).mass x ≤ (θ⁻¹)^n * (g.ref μ R v z).mass x := by
  let w := update z (g.key v) y
  change (∏ j, (g.sample μ R α (g.nbr v j) w).mass (x j)) ≤
    (θ⁻¹)^n * ∏ j, (μ.restrict (g.reduced R v j z)).mass (x j)
  rw [show (θ⁻¹) ^ n = ∏ _ : Fin n, θ⁻¹ by simp, ← prod_mul_distrib]
  refine prod_le_prod (fun j _ ↦ nonneg _ _) (fun j _ ↦ ?_)
  have h₁ : α ≤ μ.P (g.predicate R (g.nbr v j) w univ) := (ho j).1
  have h₂ : θ * μ.P (g.reduced R v j w) ≤ μ.P (g.predicate R (g.nbr v j) w univ) :=
    (ho j).2 _
  rw [← g.reduced_update R v j z y, sample, if_pos h₁]
  exact ratio μ hθ (hα.trans_le h₁) (fun a ha i _ ↦ ha i (mem_univ i)) h₂ _

lemma view_rel (π : Law Y) (hα : 0 < α) (v : A) (z : I → Y) (y : Y)
    (ho : g.ok μ R α θ v (update z (g.key v) y)) (x : Fin n → X)
    (hx : 0 < ((g.scheme μ R α h π).view v z y).mass x) : ∀ j, R (x j) y := by
  let w := update z (g.key v) y
  change 0 < ∏ j, (g.sample μ R α (g.nbr v j) w).mass (x j) at hx
  intro j
  have h₁ : α ≤ μ.P (g.predicate R (g.nbr v j) w univ) := (ho j).1
  have h₂ := prod_ne_zero_iff.mp hx.ne' j (mem_univ _)
  rw [sample, if_pos h₁] at h₂
  have h₃ := mul_ne_zero (hα.trans_le h₁).ne' h₂
  rw [restrict_mul] at h₃
  by_contra hn
  have hf : ¬g.predicate R (g.nbr v j) w univ (x j) := by
    intro hc
    have hu := hc (g.pos v j) (mem_univ _)
    simp only [w, pos_spec, update_self] at hu
    exact hn hu
  simp [ind_of_false hf] at h₃

variable [DecidableEq A] [Fintype A] [Fintype I]

/-- The records at two sites can share randomness only if they have a common
pilot (including their own pilot key and the keys attached to incident rows). -/
def footprint (v : A) : Finset I :=
  (insert v (univ.map (g.nbr v))).biUnion (fun u ↦ insert (g.key u) (univ.map (g.keys u)))

def overlap (v : A) : Finset A := {u | ∃ i ∈ g.footprint v, i ∈ g.footprint u}

variable [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]

theorem embed (π : Law Y) (D : ℕ) (hD : ∀ v, #(g.overlap v) ≤ D)
    {M ε : ℝ} (hα : 0 < α) (ha : α ≤ 1) (hθ : 0 < θ) (hh : 0 < h)
    (hr : 0 ≤ r) (hm : 0 ≤ M) (he : 0 ≤ ε)
    (hμ : ∀ x, μ.mass x ≤ r) (hπ : ∀ y, π.mass y ≤ M)
    (hok : (π.iid d).P (fun z ↦ ¬sound μ R α θ z) ≤ ε)
    (hnum : 16 * D * ((n * ε + M * (θ⁻¹)^n / h) + D * (r / α + h) +
        Fintype.card A * (r / α + M)) ≤ 1) :
    ∃ (a : A ↪ X) (b : A ↪ Y), ∀ v j, R (a (g.nbr v j)) (b v) :=
  (g.scheme μ R α h π).exists_assignment (g.ok μ R α θ) (g.ref μ R) D hD
    (n * ε) (r / α) M ((θ⁻¹)^n) (by positivity) (by positivity) hm (by positivity)
    hh hπ (g.sample_mass μ R hα ha hμ) (g.prob_ok μ R π hok)
    (g.view_bound μ R π hα hθ) (g.view_rel μ R π hα) hnum

end Grouping
end Erdos181
