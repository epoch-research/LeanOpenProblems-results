import Submission.NearAxisSmall
import Submission.RankLocal

/-!
# Uniform aperture for real near-axis 2+2 intersections

The rank cutting uses a *single* chart `(X,Y) = (x+y,y-x)` for both
families. Only the cutting takes place in that chart. On the selected
set of points we return to the original coefficients, so the small-aperture
estimate uses the original `ε` and counts true line names, not slot copies.
-/

namespace Erdos101.NearAxisGap

open Finset
open scoped Classical
noncomputable section

namespace CoeffPair
variable {E : Type*} {P Q : Finset E} {ε : ℝ} {u v : E → ℝ} (C : CoeffPair P ε u v)

/-- Keep the same designated coefficient pairs on a subset of positions. -/
def restrict (h : Q ⊆ P) : CoeffPair Q ε u v where
  first := C.first
  second := C.second
  onFirst e he := C.onFirst e (h he)
  onSecond e he := C.onSecond e (h he)
  ordered e he := C.ordered e (h he)
  smallFirst e he := C.smallFirst e (h he)
  smallSecond e he := C.smallSecond e (h he)

theorem names_restrict_subset (h : Q ⊆ P) : (C.restrict h).names ⊆ C.names :=
  union_subset_union (image_subset_image h) (image_subset_image h)

private theorem first_name {e : E} (he : e ∈ P) : C.first e ∈ C.names :=
  mem_union_left _ (mem_image_of_mem _ he)

private theorem name_spec {l : ℝ × ℝ} (hl : l ∈ C.names) :
    (∃ e ∈ P, v e = l.1 * u e + l.2) ∧ |l.1| ≤ ε := by
  rcases mem_union.mp hl with h | h
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact ⟨⟨e,he,C.onFirst e he⟩, C.smallFirst e he⟩
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact ⟨⟨e,he,C.onSecond e he⟩, C.smallSecond e he⟩

private theorem restrict_card_le (h : Q ⊆ P) (f : RankLoc.Line → RankLoc.Line)
    (R : Finset RankLoc.Line) (inj : Set.InjOn f C.names)
    (cover : ∀ e ∈ Q, ∀ l ∈ C.names, v e = l.1 * u e + l.2 → f l ∈ R) :
    (C.restrict h).names.card ≤ R.card := by
  apply card_le_card_of_injOn f _ (inj.mono (C.names_restrict_subset h))
  intro l hl
  obtain ⟨e,he,hlit⟩ := ((C.restrict h).name_spec hl).1
  exact cover e he l (C.names_restrict_subset h hl) hlit

end CoeffPair

private def turn (p : RankLoc.Pt) : RankLoc.Pt := (p.1 + p.2, p.2 - p.1)
private def turnH (l : RankLoc.Line) : RankLoc.Line :=
  ((l.1 - 1) / (l.1 + 1), 2 * l.2 / (l.1 + 1))
private def turnV (l : RankLoc.Line) : RankLoc.Line := -turnH l

private theorem turn_injective : Function.Injective turn := by
  intro p q h
  have hx : p.1 + p.2 = q.1 + q.2 := congrArg Prod.fst h
  have hy : p.2 - p.1 = q.2 - q.1 := congrArg Prod.snd h
  exact Prod.ext (by linarith only [hx,hy]) (by linarith only [hx,hy])

private theorem denom_pos {a : ℝ} (ha : |a| ≤ 1/2) : 0 < a+1 := by
  linarith only [(abs_le.mp ha).1]

private theorem turnH_neg {l : RankLoc.Line} (h : |l.1| ≤ 1/2) : (turnH l).1 < 0 :=
  div_neg_of_neg_of_pos (by linarith only [(abs_le.mp h).2]) (denom_pos h)

private theorem turnH_inj {a b : RankLoc.Line} (ha : |a.1| ≤ 1/2) (hb : |b.1| ≤ 1/2)
    (h : turnH a = turnH b) : a = b := by
  have h₁ : (a.1-1)/(a.1+1) = (b.1-1)/(b.1+1) := congrArg Prod.fst h
  have h₂ : 2*a.2/(a.1+1) = 2*b.2/(b.1+1) := congrArg Prod.snd h
  have hcross := (div_eq_div_iff (denom_pos ha).ne' (denom_pos hb).ne').mp h₁
  have hs : a.1 = b.1 := by linarith only [hcross]
  rw [hs] at h₂
  have hi := (div_left_inj' (denom_pos hb).ne').mp h₂
  exact Prod.ext hs (by linarith only [hi])

private theorem turnH_hits {l : RankLoc.Line} {p : RankLoc.Pt} (h : |l.1| ≤ 1/2)
    (he : p.2 = l.1*p.1 + l.2) : RankLoc.hits (turnH l) (turn p) := by
  change (l.1-1)/(l.1+1)*(p.1+p.2) + 2*l.2/(l.1+1) = p.2-p.1
  rw [he]
  field_simp [(denom_pos h).ne']
  ring

private theorem turnV_hits {l : RankLoc.Line} {p : RankLoc.Pt} (h : |l.1| ≤ 1/2)
    (he : p.1 = l.1*p.2 + l.2) : RankLoc.hits (turnV l) (turn p) := by
  have hit := turnH_hits (p := p.swap) h he
  change (turnH l).1*(p.2+p.1) + (turnH l).2 = p.1-p.2 at hit
  change -(turnH l).1*(p.1+p.2) + -(turnH l).2 = p.2-p.1
  linarith only [hit]

/-- A dense global near-axis configuration contains a dense local configuration
in the **original** coordinates, with both restricted rosters of size at most
`6*D*M`. The parameter `2*n` covers the union of the two global rosters. -/
theorem localize_positions {P : Finset (ℝ × ℝ)} {ε : ℝ}
    (H : CoeffPair P ε Prod.fst Prod.snd) (V : CoeffPair P ε Prod.snd Prod.fst)
    {M n D : ℕ} (hM : 1 ≤ M) (hMn : M ≤ n) (hε : ε ≤ 1/2)
    (hH : H.names.card ≤ n) (hV : V.names.card ≤ n) (hd : (2*n)^2 ≤ D*P.card) :
    ∃ (Q : Finset (ℝ × ℝ)) (hQ : Q ⊆ P), M^2 ≤ 18*D*Q.card ∧
      (H.restrict hQ).names.card ≤ 6*D*M ∧ (V.restrict hQ).names.card ≤ 6*D*M := by
  let A := H.names.image turnH
  let B := V.names.image turnV
  have aSmall (l) (hl : l ∈ H.names) := (H.name_spec hl).2.trans hε
  have bSmall (l) (hl : l ∈ V.names) := (V.name_spec hl).2.trans hε
  have sep : ∀ a ∈ A, ∀ b ∈ B, a.1 < b.1 := by
    intro a ha b hb
    obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    exact (turnH_neg (aSmall _ hl)).trans (neg_pos.mpr (turnH_neg (bSmall _ hk)))
  have on : ∀ q ∈ P.image turn,
      (∃ a ∈ A, RankLoc.hits a q) ∧ (∃ b ∈ B, RankLoc.hits b q) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact ⟨⟨_,mem_image_of_mem turnH (H.first_name hp),
      turnH_hits ((H.smallFirst _ hp).trans hε) (H.onFirst _ hp)⟩,
      ⟨_,mem_image_of_mem turnV (V.first_name hp),
      turnV_hits ((V.smallFirst _ hp).trans hε) (V.onFirst _ hp)⟩⟩
  have ha : A.card ≤ n := card_image_le.trans hH
  have hb : B.card ≤ n := card_image_le.trans hV
  have hab := card_union_le A B
  obtain ⟨S,hS,R,_,hsize,hR,hcover⟩ := RankLoc.exists_local_dense (H := A ∪ B) (D := D)
    (n := 2*n) hM (by omega) (by omega) (by omega) (by omega) sep on
    (by rwa [card_image_of_injective _ turn_injective])
  let Q := P.filter (fun p => turn p ∈ S)
  have hQ : Q ⊆ P := filter_subset _ _
  have himg : Q.image turn = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hq).2
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp (hS hp)
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hp⟩,rfl⟩
  rw [← himg, card_image_of_injective _ turn_injective] at hsize
  refine ⟨Q,hQ,hsize,(H.restrict_card_le hQ turnH R ?_ ?_).trans hR,
    (V.restrict_card_le hQ turnV R ?_ ?_).trans hR⟩
  · intro a ha b hb he
    exact turnH_inj (aSmall _ ha) (aSmall _ hb) he
  · intro e he l hl hon
    exact hcover _ (mem_union_left B (mem_image_of_mem turnH hl)) _ (mem_filter.mp he).2
      (turnH_hits (aSmall _ hl) hon)
  · intro a ha b hb he
    exact turnH_inj (bSmall _ ha) (bSmall _ hb) (neg_inj.mp he)
  · intro e he l hl hon
    exact hcover _ (mem_union_right A (mem_image_of_mem turnV hl)) _ (mem_filter.mp he).2
      (turnV_hits (bSmall _ hl) hon)

/-- Uniform real near-axis 2+2 bound. For each target density, both the
aperture and the size cutoff are chosen *before* the number of lines and
the configuration. There is no hypothesis involving `ε * P.card`. -/
theorem uniform_aperture_positions {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ n ≥ N, ∀ (P : Finset (ℝ × ℝ)) {ε : ℝ}
      (H : CoeffPair P ε Prod.fst Prod.snd) (V : CoeffPair P ε Prod.snd Prod.fst),
      ε ≤ ε₀ → H.names.card ≤ n → V.names.card ≤ n → (P.card : ℝ) < η*(n:ℝ)^2 := by
  obtain ⟨D,hD⟩ := exists_nat_ge (4/η)
  have hDR : (0:ℝ) < D := (div_pos (by norm_num) hη).trans_le hD
  have hDN : 0 < D := by exact_mod_cast hDR
  have hDη : 4 ≤ (D:ℝ)*η := (div_le_iff₀ hη).mp hD
  let ρ := 1 / (18 * (D:ℝ) * (6 * (D:ℝ))^2)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨k,hk⟩ := uniform_small_aperture_positions hρ
  let M := k+1
  let L := 6*D*M
  have hM : 1 ≤ M := Nat.succ_pos _
  have hML : M ≤ L := Nat.le_mul_of_pos_left M (Nat.mul_pos (by decide) hDN)
  have hLN : 0 < L := hM.trans hML
  have hLR : (0:ℝ) < L := by exact_mod_cast hLN
  have heps : 0 < 1/(L:ℝ)^2 := by positivity
  refine ⟨M,min (1/2) (1/(L:ℝ)^2),lt_min (by norm_num) heps,?_⟩
  intro n hn P ε H V hε hH hV
  by_contra! hd
  have hd' : (2*n)^2 ≤ D*P.card := by
    have bound : (2*(n:ℝ))^2 ≤ (D:ℝ)*(P.card:ℝ) := calc
      _ = 4*(n:ℝ)^2 := by ring
      _ ≤ ((D:ℝ)*η)*(n:ℝ)^2 := mul_le_mul_of_nonneg_right hDη (sq_nonneg _)
      _ = (D:ℝ)*(η*(n:ℝ)^2) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hDR.le
    exact_mod_cast bound
  obtain ⟨Q,hQ,hsize,h₁,h₂⟩ := localize_positions H V hM hn (hε.trans (min_le_left ..)) hH hV hd'
  have inj := (Config.ofPositions Q (H.restrict hQ) (V.restrict hQ)).injA
  have hcap : Q.card ≤ (H.restrict hQ).names.card^2 := by
    simpa only [Fintype.card_prod, Fintype.card_coe, sq] using Fintype.card_le_of_injective _ inj
  have cap : (Q.card:ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast hcap.trans (Nat.pow_le_pow_left h₁ 2)
  have hsmall : ε*(Q.card:ℝ) ≤ 1 := calc
    _ ≤ (1/(L:ℝ)^2)*(Q.card:ℝ) := mul_le_mul_of_nonneg_right (hε.trans (min_le_right ..)) (by positivity)
    _ ≤ (1/(L:ℝ)^2)*(L:ℝ)^2 := mul_le_mul_of_nonneg_left cap heps.le
    _ = 1 := div_mul_cancel₀ _ (pow_ne_zero _ hLR.ne')
  have upper := hk L ((Nat.le_succ k).trans hML) Q (H.restrict hQ) (V.restrict hQ) h₁ h₂ hsmall
  have eqn : ρ*(L:ℝ)^2 = (M:ℝ)^2/(18*(D:ℝ)) := by
    dsimp [ρ,L]
    push_cast
    field_simp
  rw [eqn] at upper
  have lower : (M:ℝ)^2 ≤ 18*(D:ℝ)*(Q.card:ℝ) := by exact_mod_cast hsize
  have clash := (lt_div_iff₀ (show 0 < 18*(D:ℝ) by positivity)).mp upper
  linarith only [clash, lower]

private theorem exists_coeffPair_of_two {E : Type*} {P : Finset E} {ε : ℝ} {u v : E → ℝ}
    (A : Finset (ℝ × ℝ)) (hA : ∀ l ∈ A, |l.1| ≤ ε)
    (h : ∀ e ∈ P, 2 ≤ (A.filter (fun l => v e = l.1*u e + l.2)).card) :
    ∃ C : CoeffPair P ε u v, C.names ⊆ A := by
  classical
  have pick (e : E) : ∃ a b : ℝ × ℝ, e ∈ P → a ∈ A ∧ b ∈ A ∧
      a.1 < b.1 ∧ v e = a.1*u e + a.2 ∧ v e = b.1*u e + b.2 := by
    by_cases he : e ∈ P
    · obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (h e he)
      obtain ⟨ha,h₁⟩ := mem_filter.mp ha
      obtain ⟨hb,h₂⟩ := mem_filter.mp hb
      have hne : a.1 ≠ b.1 := by
        intro hs
        rw [hs] at h₁
        exact hab (Prod.ext hs (by linarith only [h₁,h₂]))
      rcases lt_or_gt_of_ne hne with hs | hs
      · exact ⟨a,b,fun _ => ⟨ha,hb,hs,h₁,h₂⟩⟩
      · exact ⟨b,a,fun _ => ⟨hb,ha,hs,h₂,h₁⟩⟩
    · exact ⟨0,0,fun hp => (he hp).elim⟩
  choose a b hp using pick
  let C : CoeffPair P ε u v := {
    first := a, second := b
    onFirst := fun e he => (hp e he).2.2.2.1
    onSecond := fun e he => (hp e he).2.2.2.2
    ordered := fun e he => (hp e he).2.2.1
    smallFirst := fun e he => hA _ (hp e he).1
    smallSecond := fun e he => hA _ (hp e he).2.1 }
  exact ⟨C,union_subset (image_subset_iff.mpr (fun e he => (hp e he).1))
    (image_subset_iff.mpr (fun e he => (hp e he).2.1))⟩

/-- Incidence formulation with ordinary finite families rather than designated
slot maps. A point is counted once, even if arbitrarily many lines hit it. -/
theorem uniform_aperture_families {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ n ≥ N, ∀ (P A B : Finset (ℝ × ℝ)) {ε : ℝ},
      ε ≤ ε₀ → A.card ≤ n → B.card ≤ n →
      (∀ l ∈ A, |l.1| ≤ ε) → (∀ l ∈ B, |l.1| ≤ ε) →
      (∀ p ∈ P, 2 ≤ (A.filter (fun l => p.2 = l.1*p.1 + l.2)).card ∧
        2 ≤ (B.filter (fun l => p.1 = l.1*p.2 + l.2)).card) →
      (P.card : ℝ) < η * (n:ℝ)^2 := by
  obtain ⟨N,ε₀,hpos,h⟩ := uniform_aperture_positions hη
  refine ⟨N,ε₀,hpos,?_⟩
  intro n hn P A B ε hε ha hb sa sb hits
  obtain ⟨H,hH⟩ := exists_coeffPair_of_two (u := Prod.fst) (v := Prod.snd) A sa
    (fun e he => (hits e he).1)
  obtain ⟨V,hV⟩ := exists_coeffPair_of_two (u := Prod.snd) (v := Prod.fst) B sb
    (fun e he => (hits e he).2)
  exact h n hn P H V hε ((card_le_card hH).trans ha) ((card_le_card hV).trans hb)

end
end Erdos101.NearAxisGap
