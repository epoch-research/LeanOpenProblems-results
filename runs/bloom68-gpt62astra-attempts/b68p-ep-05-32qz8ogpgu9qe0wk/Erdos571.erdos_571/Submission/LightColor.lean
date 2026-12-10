import Submission.LightPath

/-! A finite three-color averaging lemma. Only the specified coordinates of a coloring
are constrained, so the loss depends on their number and not on the size of the host. -/
namespace Ex571.Light
open Finset

variable {I V : Type} [Fintype V]

open Classical in
private theorem card_agree (D : Finset V) (f : V → Fin 3) :
    (univ.filter fun c : V → Fin 3 => ∀ v ∈ D, c v = f v).card =
      3^(Fintype.card V - D.card) := by
  classical
  let choices (v : V) : Finset (Fin 3) := if v ∈ D then {f v} else univ
  have he : (univ.filter fun c : V → Fin 3 => ∀ v ∈ D, c v = f v) =
      Fintype.piFinset choices := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h v
      by_cases hv : v ∈ D <;> simp [choices, hv, h]
    · intro h v hv
      simpa [choices, hv] using h v
  have hc (v : V) : (choices v).card = if v ∈ D then 1 else 3 := by
    by_cases hv : v ∈ D <;> simp [choices, hv]
  rw [he, Fintype.card_piFinset]
  simp_rw [hc]
  rw [Finset.prod_ite]
  simp [filter_notMem_eq_sdiff, card_univ_sdiff]

/-- Retain at least `3^(-d)` of the objects, while giving every retained object its
prescribed colors on its entire `d`-element support. -/
theorem select_color (S : Finset I) (support : I → Finset V) (role : I → V → Fin 3)
    (d : ℕ) (hd : ∀ a ∈ S, (support a).card = d) :
    ∃ (c : V → Fin 3) (T : Finset I), T ⊆ S ∧ S.card ≤ 3^d * T.card ∧
      ∀ a ∈ T, ∀ v ∈ support a, c v = role a v := by
  classical
  let good (a : I) (c : V → Fin 3) := ∀ v ∈ support a, c v = role a v
  let C : Finset (V → Fin 3) := univ
  let T (c : V → Fin 3) := S.filter fun a => good a c
  obtain ⟨c, _, hmax⟩ := C.exists_max_image (fun c => (T c).card) univ_nonempty
  refine ⟨c, T c, filter_subset .., ?_, fun _ ha => (mem_filter.mp ha).2⟩
  let n := Fintype.card V
  have hcount : S.card * 3^(n-d) ≤ C.card * (T c).card :=
    card_mul_le_card_mul good (fun a ha => by
      change 3^(n-d) ≤ (univ.filter (good a)).card
      rw [show (univ.filter (good a)).card = _ from card_agree (support a) (role a), hd a ha]) hmax
  have hC : C.card ≤ 3^d * 3^(n-d) := by
    rw [← pow_add]
    change (univ : Finset (V → Fin 3)).card ≤ _
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (show n ≤ d+(n-d) by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^(n-d) by positivity)
  exact hcount.trans ((Nat.mul_le_mul_right _ hC).trans_eq (by ac_rfl))

/-- Roles for a retained link: two distinct branch classes and a third class for
all private vertices, including in the presence of many links with a common branch. -/
def Colored (c : V → Fin 3) (q : Link V) : Prop :=
  c q.x = 0 ∧ c q.y = 1 ∧ ∀ v ∈ q.mid, c v = 2

theorem separate_roles {G : SimpleGraph V} {k : ℕ} {s t : V} (hk : 1 ≤ k)
    (P : Finset (Link V)) (valid : ∀ q ∈ P, Valid G k s t q) :
    ∃ (c : V → Fin 3) (T : Finset (Link V)), T ⊆ P ∧ P.card ≤ 3^(k+1) * T.card ∧
      ∀ q ∈ T, Colored c q := by
  classical
  let role (q : Link V) (v : V) : Fin 3 := if v = q.x then 0 else if v = q.y then 1 else 2
  obtain ⟨c, T, hTP, hsize, agrees⟩ := select_color P (fun q => q.between.toFinset) role (k+1) (by
    intro q hq
    have v := valid q hq
    rw [List.toFinset_card_of_nodup v.nodup]
    simp [Link.between, v.len]; omega)
  refine ⟨c, T, hTP, hsize, ?_⟩
  intro q hq
  have h (v : V) (hv : v ∈ q.between) := agrees q hq v (List.mem_toFinset.mpr hv)
  obtain ⟨hxy, hm⟩ := (valid q (hTP hq)).distinct_roles
  exact ⟨by simpa [role] using h q.x q.x_mem,
    by simpa [role, Ne.symm hxy] using h q.y q.y_mem,
    fun v hv => by simpa [role, (hm v hv).1, (hm v hv).2] using h v (q.mid_mem hv)⟩

end Ex571.Light
