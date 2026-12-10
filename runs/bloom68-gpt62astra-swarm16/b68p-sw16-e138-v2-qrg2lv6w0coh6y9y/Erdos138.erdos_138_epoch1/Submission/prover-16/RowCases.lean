import Submission.RowRegime
import Submission.ProtectionTypes

/-! Deterministic case selection before conditioning the two radial tables. -/

open Finset
namespace Erdos138.RowCases
open RowRegime
variable {I : Type*} {A : Type*} [DecidableEq A]

/-- A key is used at most twice on the indicated witness positions. -/
def Thin {K : Type*} [DecidableEq K] (s : Finset I) (key : I → K) : Prop :=
  ∀ v : K, (s.filter (key · = v)).card ≤ 2

/-- Restricting the witness positions can only decrease multiplicities. -/
theorem Thin.mono {K : Type*} [DecidableEq K] {s t : Finset I} {key : I → K}
    (h : Thin s key) (ht : t ⊆ s) : Thin t key := fun v =>
  (Finset.card_le_card (Finset.filter_subset_filter _ ht)).trans (h v)

/-- Transfer counts in a row to multiplicity of dependent tagged keys across all rows. -/
theorem thin_tagged {K : A → Type*} [∀ z, DecidableEq (K z)]
    (s : Finset I) (g : I → A) (key : (t : I) → K (g t)) (T : Finset A)
    (h : ∀ z ∈ T, Thin (fiber s g z) (fun t => (⟨g t, key t⟩ : Sigma K))) :
    Thin (s.filter (g · ∈ T)) (fun t => (⟨g t, key t⟩ : Sigma K)) := by
  classical
  intro ⟨z,v⟩
  by_cases hz : z ∈ T
  · refine le_trans (Finset.card_le_card (fun t ht => ?_)) (h z hz ⟨z,v⟩)
    rcases Finset.mem_filter.mp ht with ⟨ht',hval⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht').1, ?_⟩,hval⟩
    exact congrArg Sigma.fst hval
  · have he : ((s.filter (g · ∈ T)).filter (fun t => (⟨g t,key t⟩ : Sigma K) = ⟨z,v⟩)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht₁,ht₂⟩ := Finset.mem_filter.mp ht
      have hgz : g t = z := congrArg Sigma.fst ht₂
      exact hz (hgz ▸ (Finset.mem_filter.mp ht₁).2)
    rw [he]; simp

/-- Primary witnesses after removing all rows whose prime divides the common leading coefficient. -/
theorem primary (s : Finset I) (g : I → A) (R bad : Finset A) (G : A → Bool)
    (cap : ℝ) (hcap : 0 ≤ cap) (hbad : bad.card * cap ≤ (s.card : ℝ)/40)
    (hbal : ∀ b : Bool, (s.card : ℝ)/20 ≤ ∑ z ∈ R.filter (G · ≠ b), min (len s g z : ℝ) cap)
    {H J : A → Type*} [∀ z, DecidableEq (H z)] [∀ z, DecidableEq (J z)]
    (u : (t:I) → H (g t)) (v : (t:I) → J (g t))
    (h₁ : ∀ z ∈ R \ bad, Thin (fiber s g z) (fun t => (⟨g t, u t⟩ : Sigma H)))
    (h₂ : ∀ z ∈ R \ bad, Thin (fiber s g z) (fun t => (⟨g t, v t⟩ : Sigma J))) :
    ∀ b : Bool, ∃ T : Finset I, T ⊆ s ∧ (s.card : ℝ)/40 ≤ T.card ∧
      (∀ t ∈ T, G (g t) ≠ b) ∧ Thin T (fun t => (⟨g t, u t⟩ : Sigma H)) ∧
        Thin T (fun t => (⟨g t, v t⟩ : Sigma J)) := by
  classical
  intro b
  let B := (R.filter (G · ≠ b)) \ bad
  have hsub : B ⊆ R \ bad := fun z hz => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1,(Finset.mem_sdiff.mp hz).2⟩
  let T := s.filter (g · ∈ B)
  have hw : (s.card : ℝ)/20 - bad.card * cap ≤ T.card := primary_witness s g _ bad hcap (hbal b)
  refine ⟨T, Finset.filter_subset .., by linarith, ?_, thin_tagged s g u B (fun z hz => h₁ z (hsub hz)), thin_tagged s g v B (fun z hz => h₂ z (hsub hz))⟩
  intro t ht
  exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp ((Finset.mem_filter.mp ht).2)).1).2

/-- Medium witnesses. On a heavy good row the medium hit bit has both colors at the
required rate; XOR with that row's primary bit preserves the rate. -/
theorem medium (s : Finset I) (g : I → A) (R bad : Finset A) (G : A → Bool)
    (cap : ℝ) (L : ℕ) (hL : 0 < L) (u : I → Bool)
    (hmass : (s.card : ℝ)/2 ≤ ∑ z ∈ ((R.filter fun z => cap ≤ (len s g z : ℝ)) \ bad), (len s g z : ℝ))
    (hub : ∀ z ∈ R \ bad, cap ≤ (len s g z : ℝ) → ∀ b : Bool,
      (len s g z : ℝ) / (8 * L) ≤ (((fiber s g z).filter (u · = b)).card : ℝ))
    {J : A → Type*} [∀ z, DecidableEq (J z)] (v : (t:I) → J (g t))
    (h₂ : ∀ z ∈ R \ bad, Thin (fiber s g z) (fun t => (⟨g t, v t⟩ : Sigma J))) :
    ∀ b : Bool, ∃ T : Finset I, T ⊆ s ∧ (s.card : ℝ)/(20*L) ≤ T.card ∧
      (∀ t ∈ T, xor (G (g t)) (u t) ≠ b) ∧ Thin T (fun t => (⟨g t, v t⟩ : Sigma J)) := by
  classical
  intro b
  let D := (R.filter fun z => cap ≤ (len s g z : ℝ)) \ bad
  have hsub : D ⊆ R \ bad := fun z hz => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1,(Finset.mem_sdiff.mp hz).2⟩
  let W := s.filter (fun t => xor (G (g t)) (u t) ≠ b)
  let T := W.filter (g · ∈ D)
  have hrow (z : A) (hz : z ∈ D) : (1/(8*L:ℝ)) * (len s g z : ℝ) ≤ (len W g z : ℝ) := by
    obtain hgu := hub z (hsub hz) (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2 (!(xor (G z) b))
    have hincl : (fiber s g z).filter (fun t => u t = !(xor (G z) b)) ⊆ fiber W g z := by
      intro t ht
      obtain ⟨ht, hu⟩ := Finset.mem_filter.mp ht
      obtain ⟨hs,hz'⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs, ?_⟩,hz'⟩
      rw [hz', hu]
      cases G z <;> cases b <;> decide
    have he : (len s g z : ℝ)/(8*L) ≤ (len W g z : ℝ) := hgu.trans (by exact_mod_cast Finset.card_le_card hincl)
    rwa [one_div_mul_eq_div]
  let η := (1/(8*L:ℝ))
  have hw := aggregate s g D W (η := η) (by exact div_nonneg zero_le_one (by positivity)) hrow hmass
  change η * (s.card / 2 : ℝ) ≤ (T.card : ℝ) at hw
  have hfinal : (s.card : ℝ)/(20*L) ≤ (T.card : ℝ) := calc
    _ ≤ (s.card : ℝ)/(16*L) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = η * (s.card / 2 : ℝ) := by dsimp [η]; ring
    _ ≤ _ := hw
  refine ⟨T, ?_, hfinal, ?_, ?_⟩
  · exact (Finset.filter_subset ..).trans (Finset.filter_subset ..)
  · intro t ht; exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  · apply (thin_tagged s g v D (fun z hz => h₂ z (hsub hz))).mono
    exact Finset.filter_subset_filter _ (Finset.filter_subset ..)

section Protect
open Protection
variable {A Z : Type} [DecidableEq Z] {k L M : ℕ}

/-- The two spellings differ only in treatment of the decidability witness for filtering. -/
theorem to_smallFibers {I K : Type} [DecidableEq K] {s : Finset I} {key : I → K}
    (h : Thin s key) : SmallFibers s key := by
  intro v p
  convert h v using 1
  congr 1; ext i; simp

/-- Expose a row as a subtype, so that local size, bit, and multiplicity hypotheses can
be proved by enumerating that one row in its own consecutive parameter. -/
abbrev positions (X : Layout A Z k) (a : A) (z : Z) : Finset (Fin k) :=
  fiber univ (X.lab a) z

/-- The full deterministic case analysis. In the long case only the one row's `GoodJ`
is used to guarantee the presence of both colors. Per-row bounds in the other cases
refer to the unperturbed tag probabilities, not the eventual conditioned ones. -/
theorem protected_of_rows (X : Layout A Z k) (a : A)
    [∀ z, DecidableEq (X.HKey z)] [∀ z, DecidableEq (X.JKey z)]
    (base : Z → Bool) (GoodH : (z : Z) → X.HT L z → Prop)
    (GoodJ : (z : Z) → X.Row L M z → Prop)
    (bad : Finset Z) {cap bound : ℝ} (hcap : 0 ≤ cap) (hbound : 0 ≤ bound) (hL : 0 < L)
    (ha : (bad.card : ℝ)*bound ≤ (k:ℝ)/4) (hb : (bad.card : ℝ)*cap ≤ (k:ℝ)/40)
    (balance : (k:ℝ)/4 ≤ (∑ z ∈ X.visited a, min ((positions X a z).card : ℝ) cap) →
       ∀ b : Bool, (k:ℝ)/20 ≤ ∑ z ∈ (X.visited a).filter (base · ≠ b), min ((positions X a z).card : ℝ) cap)
    (hthin : ∀ z ∈ X.visited a \ bad, Thin (positions X a z) (X.htag a) ∧ Thin (positions X a z) (X.jtag a))
    (mu : ∀ (h : ∀ z, X.HT L z) (z : Z), z ∈ X.visited a \ bad → GoodH z (h z) →
       cap ≤ ((positions X a z).card : ℝ) → ∀ b:Bool, ((positions X a z).card : ℝ)/(8*L) ≤
         (((positions X a z).filter (fun t => Layout.bit (h (X.lab a t) (X.hk a t)) = b)).card : ℝ))
    (last : ∀ (w : ∀ z, X.Row L M z) (z : Z), z ∈ X.visited a → GoodJ z (w z) →
       bound ≤ ((positions X a z).card : ℝ) → ∀ b:Bool, ∃ t ∈ positions X a z, X.col base w a t ≠ b) :
    Protected X base GoodH GoodJ a := by
  classical
  let s : Finset (Fin k) := univ
  have hs : (s.card : ℝ) = k := by simp [s]
  have hR (t : Fin k) (_ : t ∈ s) : X.lab a t ∈ X.visited a := mem_image_of_mem _ (mem_univ _)
  rcases classify s (X.lab a) (X.visited a) bad hcap hbound hR (hs.symm ▸ ha) with h|⟨z,hz,hl⟩|h
  · apply Protected.baseline
    intro b
    have hbal (y:Bool) := balance (by rwa [← hs]) y
    obtain ⟨T,_,hw,hG,hH,hJ⟩ := primary s (X.lab a) (X.visited a) bad base cap hcap (hs.symm ▸ hb)
      (fun y => hs.symm ▸ hbal y) (X.hk a) (X.jk a) (fun z hz => (hthin z hz).1) (fun z hz => (hthin z hz).2) b
    exact ⟨T, hs ▸ hw,hG,to_smallFibers hH,to_smallFibers hJ⟩
  · apply Protected.longRow
    intro w hw b hall
    obtain ⟨t,_,hn⟩ := last w z hz (hw z hz).2 hl b
    exact hn (hall t)
  · apply Protected.afterH
    intro ht hh b
    let u (t : Fin k) := Layout.bit (ht (X.lab a t) (X.hk a t))
    obtain ⟨T,_,hw,hG,hJ⟩ := medium s (X.lab a) (X.visited a) bad base cap L hL u h
      (fun z hz => mu ht z hz (hh z (Finset.mem_sdiff.mp hz).1)) (X.jk a) (fun z hz => (hthin z hz).2) b
    exact ⟨T,hs ▸ hw,hG,to_smallFibers hJ⟩

end Protect
end Erdos138.RowCases
