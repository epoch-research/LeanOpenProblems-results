import Submission.Mean

/-! # Existence of invariant means for discrete abelian groups -/

namespace Erdos508.Average
open Filter Topology Finset
noncomputable section

namespace Mean

def block (n : ℕ) : Mean ℕ where
  eval f := (∑ j ∈ range (n+1), f j) / ((n:ℝ)+1)
  add _ _ := by rw [sum_add_distrib,add_div]
  scale c {_} _ := by rw [← mul_sum,mul_div_assoc]
  const c := by simp [mul_comm _ c]; field_simp
  bound := by
    intro f c h
    rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1),div_le_iff₀ (by positivity)]
    calc
      _ ≤ ∑ j ∈ range (n+1), |f j| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _ ∈ range (n+1), c := sum_le_sum fun j _ => h j
      _ = c * ((n:ℝ)+1) := by simp [mul_comm]

private def U := Ultrafilter.of (atTop : Filter ℕ)

def natMean := limit U block

lemma succ {f : ℕ → ℝ} (h : Bnd f) : natMean (fun n => f (n+1)) = natMean f := by
  have g := h.comp Nat.succ
  have a := (to_limit U block g).sub (to_limit U block h)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique a
  apply Tendsto.mono_left _ (Ultrafilter.of_le atTop)
  obtain ⟨c,hc⟩ := h
  refine squeeze_zero_norm (a := fun n : ℕ => (c+c) / ((↑n:ℝ)+1)) ?_ ?_
  · intro n
    have e := Finset.sum_range_sub f (n+1)
    rw [sum_sub_distrib] at e
    change ‖(∑ j ∈ range (n+1), f (j+1)) / _ - (∑ j ∈ range (n+1), f j) / _‖ ≤ _
    rw [Real.norm_eq_abs,← sub_div,e,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hc _) (hc _))) (by positivity)
  · simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c+c)

variable {α β γ : Type*} (M : Mean α) (N : Mean β)

lemma nested_bnd (φ : α → β → γ) {f : γ → ℝ} (h : Bnd f) :
    Bnd (fun x => N (fun y => f (φ x y))) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨_,fun x => N.bound (fun y => hc (φ x y))⟩

def nested (φ : α → β → γ) : Mean γ where
  eval f := M (fun x => N (fun y => f (φ x y)))
  add := by
    intro f g hf hg
    exact (M.cong (fun x => N.add (hf.comp (φ x)) (hg.comp (φ x)))).trans
      (M.add (nested_bnd N φ hf) (nested_bnd N φ hg))
  scale := by
    intro c f hf
    exact (M.cong (fun x => N.scale c (hf.comp (φ x)))).trans (M.scale c (nested_bnd N φ hf))
  const c := by simp [M.const,N.const]
  bound h := M.bound fun _ => N.bound fun _ => h _

variable {G : Type*} [CommMonoid G]

def Fixed (m : Mean G) (s : G) :=
  ∀ f : G → ℝ, Bnd f → m (fun x => f (s*x)) = m f

lemma fixed_cyclic (a : G) : (natMean.along (fun n => a ^ n)).Fixed a := by
  intro f hf
  have e := succ (hf.comp (fun n : ℕ => a ^ n))
  simpa only [along,pow_succ'] using e

lemma fixed_left {u v : Mean G} {s : G} (hu : u.Fixed s) :
    (u.nested v (· * ·)).Fixed s := by
  intro f hf
  have e := hu _ (nested_bnd v (· * ·) hf)
  simpa only [nested,mul_assoc] using e

lemma fixed_right {u v : Mean G} {s : G} (hv : v.Fixed s) :
    (u.nested v (· * ·)).Fixed s := by
  intro f hf
  apply u.cong
  intro x
  have e := hv _ (hf.comp (x * ·))
  simpa only [mul_left_comm x s] using e

lemma fixed_set (A : Finset G) : ∃ m : Mean G, ∀ s ∈ A, m.Fixed s := by
  classical
  induction A using Finset.induction with
  | empty => exact ⟨point 1,by simp⟩
  | @insert a A _ ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨(natMean.along (fun n : ℕ => a ^ n)).nested v (· * ·), fun s hs => ?_⟩
    rcases mem_insert.mp hs with rfl|h
    · exact fixed_left (v := v) (fixed_cyclic _)
    · exact fixed_right (hv s h)

end Mean

theorem invariant (G : Type*) [CommMonoid G] : ∃ m : Mean G, ∀ s, m.Fixed s := by
  choose a ha using Mean.fixed_set (G := G)
  let u := Ultrafilter.of (atTop : Filter (Finset G))
  refine ⟨Mean.limit u a, fun s f hf => Mean.limit_eq (hf.comp (s * ·)) hf ?_⟩
  have e : ∀ᶠ b in (u : Filter (Finset G)), {s} ≤ b :=
    (eventually_ge_atTop ({s} : Finset G)).filter_mono (Ultrafilter.of_le atTop)
  exact e.mono fun b h => ha b s (h (mem_singleton_self _)) _ hf

theorem add_invariant (G : Type*) [AddCommMonoid G] :
    ∃ m : Mean G, ∀ s, ∀ f : G → ℝ, Bnd f → m (fun x => f (s+x)) = m f := by
  obtain ⟨m,h⟩ := invariant (Multiplicative G)
  exact ⟨m,h⟩

end
end Erdos508.Average
