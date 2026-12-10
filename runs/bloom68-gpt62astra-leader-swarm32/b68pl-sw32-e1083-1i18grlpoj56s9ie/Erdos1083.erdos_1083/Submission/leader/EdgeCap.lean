import Submission.EdgeThinning
import Submission.DimensionCap

/-! # The final distance-cap exponent from low and exceptional edge counts -/
namespace Erdos1083.EdgeCap
open Filter

/-- Absorb the fixed coefficient and the exact dyadic-logarithm loss coming from `edge_bound`. -/
theorem eventually_absorb_log (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (3:ℝ)+20*(Nat.log 2 (n^2)+1:ℝ) ≤ (n:ℝ)^η := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop hη).bound (show 0 < Real.log 2/80 by positivity)
  have hn := (tendsto_rpow_atTop hη).eventually_ge_atTop 46
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually hlog,
    tendsto_natCast_atTop_atTop.eventually hn] with n hn' hl hp
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have hL : (Nat.log 2 (n^2):ℝ) ≤ (2*Real.log n)/Real.log 2 := by
    have h := Real.natLog_le_logb (n^2) 2
    push_cast at h
    simpa [Real.logb, Real.log_pow] using h
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1),
    abs_of_nonneg (Real.rpow_nonneg hn0 η)] at hl
  have h := (le_div_iff₀ hlog2).mp hL
  have hm : 20*(Nat.log 2 (n^2):ℝ) ≤ (n:ℝ)^η/2 := by
    rw [le_div_iff₀ (by norm_num)]; apply le_of_mul_le_mul_right (a := Real.log 2)
    · nlinarith only [h, hl]
    · exact hlog2
  linarith

/-- Compare powers at one cloud size. `L` is the logarithmic factor, `t` the number of
retained directed segments, `A` the total exceptional square mass. All implicit constants from
the geometric estimates can be absorbed in the slack `η` *before* this lemma. -/
theorem lower_of_energy {a η n s t D c L A : ℝ} (hn : 1 ≤ n) (hη : 0 < η)
    (hs : 0 ≤ s) (_ht : 0 ≤ t) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hlog : 3+20*L ≤ n^η) (hden : n^2 ≤ t*n^η)
    (hrad : D+1 ≤ n^(2-a+η)) (hcl : c ≤ n^η) (htail : A ≤ n^(4-a+η))
    (hE : t^2 ≤ s*(2*n^2*(D+1) + 20*L*c*n^2*(D+1) + A)) :
    n^(a-5*η) ≤ s := by
  have hn0 : 0 < n := by linarith
  let w := n^η
  let q := n^(2-a)
  have hw : 1 ≤ w := Real.one_le_rpow hn hη.le
  have hq : 0 < q := Real.rpow_pos_of_pos hn0 _
  have h42 : n^(4-a) = n^2*q := by
    rw [show (4:ℝ)-a=2+(2-a) by ring, Real.rpow_add hn0]; norm_num [q]
  have hw2 : w ≤ w^2 := by nlinarith
  have hBw : n^2*q*w ≤ n^2*q*w^2 := mul_le_mul_of_nonneg_left hw2 (by positivity)
  change c ≤ w at hcl
  rw [Real.rpow_add hn0] at hrad htail
  rw [h42] at htail
  change D+1 ≤ q*w at hrad
  change A ≤ n^2*q*w at htail
  have hcap : 2*n^2*(D+1)+20*L*c*n^2*(D+1)+A ≤ n^2*q*w^3 := by
    calc _ ≤ 2*n^2*(q*w)+20*L*c*n^2*(q*w)+n^2*q*w := by gcongr
         _ ≤ 2*n^2*(q*w)+20*L*w*n^2*(q*w)+n^2*q*w := by gcongr
         _ ≤ (3+20*L)*(n^2*q*w^2) := by nlinarith only [hBw]
         _ ≤ w*(n^2*q*w^2) := mul_le_mul_of_nonneg_right hlog (by positivity)
         _ = _ := by ring
  have hn4 : n^4 ≤ s*(n^(4-a)*w^5) := by
    rw [h42]
    calc n^4 = (n^2)^2 := by ring
         _ ≤ (t*w)^2 := by gcongr
         _ = t^2*w^2 := by ring
         _ ≤ (s*(n^2*q*w^3))*w^2 := by gcongr; exact hE.trans (mul_le_mul_of_nonneg_left hcap hs)
         _ = _ := by ring
  apply le_of_mul_le_mul_right (a := n^(4-a)*w^5) _ (by positivity)
  apply le_trans _ hn4
  have h5 : w^5 = n^(5*η) := by rw [mul_comm (5:ℝ), Real.rpow_mul hn0.le]; norm_num [w]
  rw [h5, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
  norm_num [show (a-5*η+(4-a+5*η)) = (4:ℝ) by ring]

open Finset EdgeThinning
variable {X γ : Type*} [MetricSpace X] [DecidableEq X]

/-- The finite incidence certificate expected from the fixed-apex wall bounds together with a
high-motion error cover. For `d≥4` one uses an empty error index set. No requirement that
sources in `R` have positive degree, or that pruned segments be symmetric. -/
structure Cover (P : Finset X) (γ : Type*) where
  S : Finset (X × X)
  hS : S ⊆ P.offDiag
  R : (X × X) → Finset (X × X)
  E : Finset γ
  C : γ → Finset (X × X)
  D : ℕ
  c : ℕ
  closure : ClosureBound R (P ×ˢ P) (P ×ˢ P) D c
  cover : ∀ p ∈ S, ∀ q ∈ S, dist p.1 p.2 = dist q.1 q.2 →
      (p.2,q.2) ∈ R (p.1,q.1) ∨ ∃ e ∈ E, (p.1,q.1) ∈ C e ∧ (p.2,q.2) ∈ C e

/-- Required estimates up to an arbitrarily small power. In particular the retained segment
density and the hereditary-closure coefficient may *both* suffer a subpower loss. -/
structure BoundsOn {Q : Finset X} (w : Cover Q γ) (n : ℕ) (a η : ℝ) : Prop where
  density : (n:ℝ)^2 ≤ (w.S.card:ℝ) * (n:ℝ)^η
  radius : (w.D:ℝ)+1 ≤ (n:ℝ)^(2-a+η)
  smallClosure : (w.c:ℝ) ≤ (n:ℝ)^η
  highTail : ((∑ e ∈ w.E, (w.C e).card^2:ℕ):ℝ) ≤ (n:ℝ)^(4-a+η)

abbrev Bounds {P : Finset X} (w : Cover P γ) (a η : ℝ) := BoundsOn w P.card a η

/-- Extend the incidence relation by zero outside a retained subcloud. This lets the original
cardinality determine the power budgets even if the auxiliary geometry deleted some *sites*. -/
noncomputable def Cover.enlarge {P Q : Finset X} (w : Cover Q γ) (hQ : Q ⊆ P) : Cover P γ := by
  classical
  let U := Q ×ˢ Q
  let R (x : X × X) := if x ∈ U then w.R x ∩ U else ∅
  have hmass (T : Finset (X × X)) (x) : mass R T x = if x ∈ U then mass w.R (T ∩ U) x else 0 := by
    by_cases hx : x ∈ U
    · simp only [if_pos hx]; rw [mass_eq_card, mass_eq_card]; congr 1; ext p; simp [R,hx]; tauto
    · simp [mass,R,hx]
  refine ⟨w.S, w.hS.trans (Finset.offDiag_mono hQ), R, w.E, w.C, w.D, w.c, ?_, ?_⟩
  · intro T hT
    have hx : ((P ×ˢ P).filter (fun x => w.D < mass R T x)) ⊆ U.filter (fun x => w.D < mass w.R (T∩U) x) := by
      intro x h; obtain ⟨_,hx⟩ := mem_filter.mp h; rw [hmass] at hx
      split_ifs at hx with hU
      · exact mem_filter.mpr ⟨hU,hx⟩
      · omega
    exact (card_le_card hx).trans ((w.closure (T∩U) inter_subset_right).trans
      (Nat.mul_le_mul_left _ (card_le_card inter_subset_left)))
  · intro p hp q hq he
    obtain ⟨hp1,hp2,_⟩ := mem_offDiag.mp (w.hS hp)
    obtain ⟨hq1,hq2,_⟩ := mem_offDiag.mp (w.hS hq)
    apply (w.cover p hp q hq he).imp _ id; intro h
    have h1 : (p.1,q.1) ∈ U := mem_product.mpr ⟨hp1,hq1⟩
    have h2 : (p.2,q.2) ∈ U := mem_product.mpr ⟨hp2,hq2⟩
    simp [R,h1,h,h2]

/-- Raw wall estimates often specify an exceptional closure rather than the count of dense
rows itself. Only the exceptional-set size, not any matroid properties, is needed. -/
theorem closure_of_exception {α β : Type*} [DecidableEq β] (R : α → Finset β)
    (G : Finset α) (Y : Finset β) (D c : ℕ)
    (h : ∀ T ⊆ Y, ∃ B : Finset α, B.card ≤ c*T.card ∧ ∀ z ∈ G, z ∉ B →
                        (T.filter (· ∈ R z)).card ≤ D) : ClosureBound R G Y D c := by
  intro T hT
  obtain ⟨B,hB,hr⟩ := h T hT
  refine (card_le_card (t := B) ?_).trans hB; intro x hx
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  rw [mass_eq_card] at hm; by_contra hn; exact hm.not_ge (hr _ hx hn)

/-- Small-palette contradiction certificates. Here `a=2/d` for either the Euclidean or
spherical induction at intrinsic dimension `d`. The geometric counting problem is only posed
under the stricter palette hypothesis. -/
def Certificates (γ : Type*) (family : Finset X → Prop) (a : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset X, P.card = n → family P → (distinctDistances P:ℝ) < (n:ℝ)^(a-δ) →
      ∃ w : Cover P γ, Bounds w a η

theorem certificates_of_subcloud {family : Finset X → Prop} {a : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ∀ P : Finset X, P.card=n → family P → (distinctDistances P:ℝ) < (n:ℝ)^(a-δ) →
        ∃ Q ⊆ P, ∃ w : Cover Q γ, BoundsOn w n a η) : Certificates γ family a := by
  intro δ hδ η hη; filter_upwards [h δ hδ η hη] with n hn
  intro P hP hF hs; obtain ⟨Q,hQ,w,hb⟩ := hn P hP hF hs
  subst n; exact ⟨w.enlarge hQ, ⟨hb.density,hb.radius,hb.smallClosure,hb.highTail⟩⟩

theorem eventual_lower_of_cover {family : Finset X → Prop} {a : ℝ}
    (h : Certificates γ family a) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, P.card=n → family P → (n:ℝ)^(a-δ) ≤ distinctDistances P := by
  let η := δ/5
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [h δ hδ η hη, eventually_absorb_log η hη, eventually_ge_atTop 1] with n hN hL hn
  intro P hP hF
  by_contra! hc
  obtain ⟨w, hw⟩ := hN P hP hF hc
  have hen := good_segment_bound P w.S w.hS w.R w.E w.C w.D w.c w.closure w.cover
  apply hc.not_ge
  rw [← hP] at hc hn hL ⊢
  have E := lower_of_energy (a := a) (η := η) (n := (P.card:ℝ)) (s := (distinctDistances P:ℝ))
    (t := (w.S.card:ℝ)) (D := (w.D:ℝ)) (c := (w.c:ℝ)) (L := (Nat.log 2 (P.card^2):ℝ)+1)
    (A := ((∑ e ∈ w.E, (w.C e).card^2):ℕ)) (by exact_mod_cast hn) hη
    (by positivity) (by positivity) (by positivity) (by positivity) hL hw.density hw.radius hw.smallClosure hw.highTail
    (by exact_mod_cast hen)
  rwa [show 5*η=δ by dsimp [η]; ring] at E

/-- Uniform predicate used in the dimension induction. This applies to the family of all
Euclidean clouds, or to the family of unit-norm clouds in one higher dimension. -/
theorem cap_of_cover {d : ℕ} (hd : 0 < d) {family : Finset X → Prop}
    (h : Certificates γ family (2/(d:ℝ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset X, family P →
        (P.card:ℝ) ≤ C * ((distinctDistances P:ℝ)+1)^((d:ℝ)/2+ε) := by
  let b := (d:ℝ)/2+ε
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hb : 0 < b := by dsimp [b]; positivity
  let δ := 2/(d:ℝ) - 1/b
  have hδ : 0 < δ := by
    dsimp [δ]; apply sub_pos.mpr
    rw [div_lt_div_iff₀ hb hd']; dsimp [b]; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_lower_of_cover h δ hδ)
  refine ⟨max (N:ℝ) 1, le_max_right .., ?_⟩
  intro P hP
  have hpal : 1 ≤ ((distinctDistances P:ℝ)+1)^b := Real.one_le_rpow (by exact le_add_of_nonneg_left (Nat.cast_nonneg _)) hb.le
  by_cases hn : N ≤ P.card
  · have hlow := hN P.card hn P rfl hP
    rw [show (2:ℝ)/d-δ=1/b by dsimp [δ]; ring] at hlow
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) (1/b))
      (hlow.trans (show (distinctDistances P:ℝ) ≤ (distinctDistances P:ℝ)+1 by linarith)) hb.le
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hb.ne', Real.rpow_one] at hh
    exact hh.trans (le_mul_of_one_le_left (by positivity) (le_max_right _ _))
  · have hN' : (P.card:ℝ) ≤ N := by exact_mod_cast Nat.le_of_not_ge hn
    exact (hN'.trans (le_max_left ..)).trans (le_mul_of_one_le_right (le_trans zero_le_one (le_max_right ..)) hpal)

open scoped EuclideanGeometry
open Classical in
/-- Euclidean branch output, in exactly the notation of the dimension induction. -/
theorem euclidean_of_certificates {d : ℕ} (hd : 0 < d)
    (h : Certificates γ (fun _ : Finset (ℝ^d) => True) (2/(d:ℝ))) : DimensionCap.Euclidean d := by
  intro ε hε; simpa only [forall_const] using cap_of_cover hd h ε hε

open Classical in
/-- Spherical branch output; the sphere has *intrinsic* dimension `d`. -/
theorem spherical_of_certificates {d : ℕ} (hd : 0 < d)
    (h : Certificates γ (fun P : Finset (ℝ^(d+1)) => ∀ x ∈ P, ‖x‖=1) (2/(d:ℝ))) : DimensionCap.Spherical d :=
  cap_of_cover hd h

end Erdos1083.EdgeCap
