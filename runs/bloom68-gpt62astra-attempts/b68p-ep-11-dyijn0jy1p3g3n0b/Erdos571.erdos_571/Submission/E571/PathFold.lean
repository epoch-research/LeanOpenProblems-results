import Submission.E571.LinkTools

/-! One fold: remove the terminal role of the test scaffold while adding that
edge to the actual link. Short fibers of the removed role have vanishing mass. -/
noncomputable section
open SimpleGraph Function Filter
open scoped Classical Topology BigOperators
namespace Erdos571.Upper
open PathTools
namespace HostSeq
variable {β : ℝ} (H : HostSeq β)

/-- Restrict a thin test to an interval of a longer scaffold, asking for the
error directly in the larger scaffold's normalization. -/
theorem lift_thin {r q s : ℕ} (thin : H.Thin r s) (c : (Path r).Copy (Path q)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ℕ, ∀ᶠ i in atTop, H.mass (Path q) (fun i f => Link (H.G i) s P (f (c 0)) (f (c (Fin.last r)))) i < δ := by
  let C := (H.K : ℝ) ^ (Nat.card (Fin (q+1)) - Nat.card (Fin (r+1)))
  have hC : 0 ≤ C := pow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨P,hP⟩ := thin (δ / (C+1)) (by positivity)
  refine ⟨P,?_⟩
  filter_upwards [hP] with i hi
  let amp (j : ℕ) (f : Fin (r+1) → H.V j) := Link (H.G j) s P (f 0) (f (Fin.last r))
  have hb := (H.mass_lift_bounds (isTree r) (isTree q) c amp i).2
  have hh := (lt_div_iff₀ (show 0 < C+1 by positivity)).mp hi
  have hn := H.mass_nonneg (Path r) amp i
  change H.mass (Path q) (fun i f => Link (H.G i) s P (f (c 0)) (f (c (Fin.last r)))) i ≤ C * H.mass (Path r) amp i at hb
  change H.mass (Path r) amp i * (C+1) < δ at hh
  linarith

/-- A uniformly bounded number of possible first vertices after fixing the suffix
costs `O(1/d)` in the full path normalization. -/
theorem mass_restricted_tip {r P : ℕ} (T : ∀ i, (Fin (r+1) → H.V i) → Finset (H.V i))
    (hT : ∀ i f, (T i f).card ≤ P) (i : ℕ) :
    H.mass (Path (r+1)) (fun i f => f 0 ∈ T i (f ∘ dropFirst r)) i ≤ (H.K : ℝ)^r * P / H.d i := by
  let X := {f : Path (r+1) →g H.G i // f 0 ∈ T i (f ∘ dropFirst r)}
  let sub (f : X) := f.val.comp (dropFirst r).toHom
  have hb (p : Path r →g H.G i) : Nat.card {f // sub f = p} ≤ P := by
    let tip (x : {f // sub f = p}) : T i p := ⟨x.val.val 0, by
      have h : x.val.val 0 ∈ T i (sub x.val) := x.val.prop
      simpa only [x.prop] using h⟩
    have hi : Injective tip := fun a b he => Subtype.ext (Subtype.ext (ext_dropFirst
      (a.prop.trans b.prop.symm) (congrArg (fun z : T i p => z.val) he)))
    exact (Nat.card_le_card_of_injective tip hi).trans (by simpa using hT i p)
  have hcard : Nat.card X ≤ H.n i * (H.K * H.d i)^r * P :=
    (card_le_fibers sub hb).trans (Nat.mul_le_mul_right _ (by simpa using (H.card_hom_bounds (isTree r) i).2))
  unfold mass
  rw [Nat.card_fin, Nat.add_sub_cancel]
  apply (div_le_div_iff₀ (H.scale_pos _ _) (by exact_mod_cast H.dpos i)).mpr
  have hc : (Nat.card X : ℝ) ≤ (H.n i : ℝ) * ((H.K : ℝ)*H.d i)^r * P := by exact_mod_cast hcard
  calc
    (Nat.card X : ℝ) * H.d i ≤ _ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = _ := by rw [scale,pow_succ,mul_pow]; ring

theorem rare_restricted_tip {r P : ℕ} (T : ∀ i, (Fin (r+1) → H.V i) → Finset (H.V i))
    (hT : ∀ i f, (T i f).card ≤ P) : H.Rare (Path (r+1)) (fun i f => f 0 ∈ T i (f ∘ dropFirst r)) := by
  apply squeeze_zero (H.mass_nonneg _ _) (H.mass_restricted_tip T hT)
  have hd : Tendsto (fun i => (H.d i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp H.dgrow
  simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
    (tendsto_inv_atTop_zero.comp hd).const_mul ((H.K : ℝ)^r * P)

/-- Thinness of `(s+1)`-links on the shortened scaffold implies thinness of
`s`-links on the original one. The new and old thresholds depend only on the error. -/
theorem thin_of_fold {q s : ℕ} (hq : 2 ≤ q) (hs : 0 < s) (thin : H.Thin (q-1) (s+1)) : H.Thin q s := by
  classical
  rcases q with _ | r
  · omega
  simp only [Nat.succ_sub_one] at thin
  intro ε hε
  let δ := ε/3
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨P,hP⟩ := H.lift_thin thin (dropFirst r) hδ
  let tips (i : ℕ) (p : Fin (r+1) → H.V i) := Finset.univ.filter (fun x => x ≠ p (Fin.last r) ∧
    (H.G i).Adj (p 0) x ∧ Link (H.G i) s (P+1) x (p (Fin.last r)))
  let short (i : ℕ) (p : Fin (r+1) → H.V i) := if (tips i p).card ≤ P then tips i p else ∅
  have hc (i p) : (short i p).card ≤ P := by dsimp only [short]; split <;> simp_all
  have ht := (H.rare_iff _ _).mp (H.rare_restricted_tip short hc) δ hδ
  have hin := (H.rare_iff _ _).mp (H.rare_noninjective (isTree (r+1))) δ hδ
  let folded (i : ℕ) (f : Fin ((r+1)+1) → H.V i) := Link (H.G i) (s+1) P (f (dropFirst r 0)) (f (dropFirst r (Fin.last r)))
  let tiny (i : ℕ) (f : Fin ((r+1)+1) → H.V i) := f 0 ∈ short i (f ∘ dropFirst r)
  let orig (i : ℕ) (f : Fin ((r+1)+1) → H.V i) := Link (H.G i) s (P+1) (f 0) (f (Fin.last (r+1)))
  refine ⟨P+1,?_⟩
  filter_upwards [ht,hin,hP] with i ht hin hp
  have hb := H.mass_mono (Path (r+1)) (P := orig) (Q := fun j f => ¬Injective f ∨ (folded j f ∨ tiny j f)) i
    (fun f ho => by
      by_cases hi : Injective f
      · right
        let p := (f : Fin ((r+1)+1) → H.V i) ∘ dropFirst r
        have ho' : Link (H.G i) s (P+1) (f 0) (p (Fin.last r)) := by
          simpa only [p, Function.comp_apply, dropFirst_apply, Fin.succ_last] using ho
        have hwb : p 0 ≠ p (Fin.last r) := (hi.comp (dropFirst r).injective).ne (fun e => by
          have : 0 = r := congrArg Fin.val e; omega)
        by_cases hl : (tips i p).card ≤ P
        · right
          change f 0 ∈ short i p
          rw [show short i p = tips i p from if_pos hl]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Link.ends_ne ho' hs,(adj_first f).symm,ho'⟩
        · exact Or.inl (Link.of_neighbors hwb (tips i p) (by omega) (fun x hx => (Finset.mem_filter.mp hx).2.2))
      · exact Or.inl hi)
  have h₁ := H.mass_or_le (Path (r+1)) (fun _ f => ¬Injective f) (fun j f => folded j f ∨ tiny j f) i
  have h₂ := H.mass_or_le (Path (r+1)) folded tiny i
  change H.mass (Path (r+1)) tiny i < δ at ht
  change H.mass (Path (r+1)) folded i < δ at hp
  change H.mass (Path (r+1)) orig i < ε
  dsimp only [δ] at ht hin hp
  linarith
end HostSeq
end Erdos571.Upper
