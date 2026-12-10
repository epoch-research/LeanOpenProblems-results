import Submission.F96SupportCharge

/-!
# Physical interfaces for the supported-role lift

Ordinary points, possibly varying finite lists, and real polynomials with arbitrary
coefficients. `CartesianCover` is the literal result of specializing f368 at the
input support. `PointPower` counts *true centers*, not candidate pairs or completions.
-/

noncomputable section
namespace Erdos104.F96SupportLift
open F96Cleanup F96Cleanup.Stars F96BadLabels F96KST F96Packet F96WallPower PinTable Finset
open Classical in
attribute [local instance] propDecidable

variable {E ι : Type*} {D : Stars E} {K : ι → Set ℂ} {Γ : Set ℂ}

def CircleBound (Γ : Set ℂ) (d : ℕ) : Prop := ∀ q : ℂ, (∃ v : ℂ, dist q v = 1 ∧ v ∉ Γ) →
  ∀ S : Finset ℂ, (∀ b ∈ S, b ∈ Γ ∧ dist q b = 1) → S.card ≤ d

theorem CircleBound.menu {d : ℕ} (bound : CircleBound Γ d) (G : D.Certified)
    (supported : ∀ e ∈ D.es, D.b e ∈ Γ) (off : ∀ e ∈ D.es, D.a e ∉ Γ) : CircleMenu D d := by
  classical
  let B (q : ℂ) := (D.es.filter fun e => q ∈ D.choices e).image D.b
  have bars {e : E} (he : e ∈ D.es) {q : ℂ} (hq : q ∈ D.choices e) :
      dist q (D.a e) = 1 ∧ dist q (D.b e) = 1 := by
    have cen := (G.center_iff he _).2 ⟨q,hq,rfl⟩
    exact ⟨(onUnit_split_iff_dist ..).1 cen.1,(onUnit_split_iff_dist ..).1 cen.2⟩
  refine ⟨B,fun q => ?_,fun e he q hq => mem_image_of_mem _ (mem_filter.mpr ⟨he,hq⟩)⟩
  rcases (B q).eq_empty_or_nonempty with hem | ⟨b,hb⟩
  · simp [hem]
  obtain ⟨e,he,_⟩ := mem_image.mp hb
  obtain ⟨he,hq⟩ := mem_filter.mp he
  apply bound q ⟨D.a e,(bars he hq).1,off e he⟩
  rintro b hb
  obtain ⟨e,he,rfl⟩ := mem_image.mp hb
  obtain ⟨he,hq⟩ := mem_filter.mp he
  exact ⟨supported e he,(bars he hq).2⟩

def Double (b a z x : ℂ) : Prop := ∃ q r : Pt ℂ,
  Genuine (split b) (split a) (split z) q ∧ Genuine (split b) (split a) (split x) r

def FiniteCover (Γ : Set ℂ) (K : ι → Set ℂ) : Prop := ∀ z x : ℂ, z ≠ x → ∀ S : Finset ℂ,
  (∀ a ∈ S, ∃ b ∈ Γ, Double b a z x) → ∃ i, ∀ a ∈ S, a ∈ K i

private theorem swap_g {a b z q : Pt ℂ} (h : Genuine a b z q) : Genuine b a z q := by
  refine ⟨h.1.symm,h.2.1,fun az => h.2.2 ?_⟩
  unfold area at *; linear_combination -az

theorem FiniteCover.on_marks (cov : FiniteCover Γ K) (supported : ∀ e ∈ D.es, D.b e ∈ Γ) : Cover D K := by
  classical
  intro z x hx
  let H := D.es.filter fun e => D.c e = z ∧ At D e z (D.q e) ∧ At D e x (D.q' e)
  have paired (a) (ha : a ∈ H.image D.a) : ∃ b ∈ Γ, Double b a z x := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨he,_,gt,ga⟩ := mem_filter.mp he
    exact ⟨D.b e,supported e he,_,_,swap_g gt,swap_g ga⟩
  obtain ⟨i,hi⟩ := cov z x hx.symm _ paired
  exact ⟨i,fun e he hz gt ga => hi _ (mem_image_of_mem _ (mem_filter.mpr ⟨he,hz,gt,ga⟩))⟩

abbrev Equation := MvPolynomial (Fin 2) ℝ
abbrev EquationOf (m : ℕ) := {F : Equation // F ≠ 0 ∧ F.totalDegree ≤ m}
def cart (z : ℂ) : Fin 2 → ℝ := ![z.re,z.im]
def locus (F : Equation) : Set ℂ := {z | MvPolynomial.eval (cart z) F = 0}
def carriers (m : ℕ) (Q : EquationOf m) : Set ℂ := locus Q.val

def CartesianCover (F : Equation) (m : ℕ) : Prop := ∀ z x : ℂ, z ≠ x → ∀ S : Finset ℂ,
  (∀ a ∈ S, ∃ b : ℂ, MvPolynomial.eval (cart b) F = 0 ∧ Double b a z x) →
  ∃ Q : Equation, Q ≠ 0 ∧ Q.totalDegree ≤ m ∧ ∀ a ∈ S, MvPolynomial.eval (cart a) Q = 0

theorem CartesianCover.finite {F : Equation} {m : ℕ} (h : CartesianCover F m) :
    FiniteCover (locus F) (carriers m) := by
  intro z x hz S hs
  obtain ⟨Q,hQ,hd,hits⟩ := h z x hz S hs
  exact ⟨⟨Q,hQ,hd⟩,hits⟩

def Ordinary (a b c q : ℂ) : Prop := (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
  dist q a = 1 ∧ dist q b = 1 ∧ dist q c = 1

abbrev RoleTest := ℂ → ℂ → ℂ → ℂ → Prop

def PointPower (P : RoleTest) (C h : ℕ) : Prop := ∀ (Q : Finset ℂ) (a b c : Q → ℂ) (n j : ℕ),
  0 < j → C*(j+1)^h ≤ n → (univ.image a).card ≤ n → (univ.image b).card ≤ n →
  (univ.image c).card ≤ n → (∀ q, Ordinary (a q) (b q) (c q) q.val) →
  (∀ q, P (a q) (b q) (c q) q.val) → j*Q.card ≤ n^2

theorem PointPower.on_marks {P : RoleTest} {C h n j : ℕ} (p : PointPower P C h)
    (S : Finset E) (a b c q : E → ℂ) (hi : Set.InjOn q S) (hj : 0 < j) (large : C*(j+1)^h ≤ n)
    (ha : (S.image a).card ≤ n) (hb : (S.image b).card ≤ n) (hc : (S.image c).card ≤ n)
    (stars : ∀ e ∈ S, Ordinary (a e) (b e) (c e) (q e)) (ok : ∀ e ∈ S, P (a e) (b e) (c e) (q e)) :
    j*S.card ≤ n^2 := by
  classical
  let Q := S.image q
  have ex (v : Q) : ∃ e ∈ S, q e = v.val := mem_image.mp v.property
  choose e mem cen using ex
  have sub (f : E → ℂ) : univ.image (f ∘ e) ⊆ S.image f := by
    intro v hv; obtain ⟨t,_,rfl⟩ := mem_image.mp hv; exact mem_image_of_mem _ (mem t)
  rw [← (card_image_of_injOn hi)]
  exact p Q (a ∘ e) (b ∘ e) (c ∘ e) n j hj large ((card_le_card (sub _)).trans ha)
    ((card_le_card (sub _)).trans hb) ((card_le_card (sub _)).trans hc)
    (fun v => cen v ▸ stars _ (mem v)) (fun v => cen v ▸ ok _ (mem v))

theorem ordinary_of_genuine {a b c q : ℂ} (g : Genuine (split a) (split b) (split c) (split q)) : Ordinary a b c q :=
  ⟨distinct_sites g,(onUnit_split_iff_dist ..).1 g.1.1,(onUnit_split_iff_dist ..).1 g.1.2,
    (onUnit_split_iff_dist ..).1 g.2.1⟩

theorem next_of_pointPower {C h : ℕ} (A : Actual D) (P : ι → RoleTest) (power : ∀ i, PointPower (P i) C h)
    (keep : ∀ i e, e ∈ D.es → D.a e ∈ K i → P i (D.a e) (D.b e) (D.c e) (D.q e)) : Next D K C h := by
  intro i H sub n j hj large ha hb hc on
  exact (power i).on_marks H D.a D.b D.c D.q (A.true_inj.mono sub) hj large ha hb hc
    (fun e he => ordinary_of_genuine (A.genuine e (sub he))) (fun e he => keep i e (sub he) (on e he))

def WallAt (Γ : Set ℂ) (A g : ℕ) : Prop := ∀ {E : Type} (D : Stars E) (n j : ℕ),
  (∀ e ∈ D.es, At D e (D.c e) (D.q e)) → Set.InjOn D.q D.es → (∀ e ∈ D.es, D.b e ∈ Γ) →
  (D.es.image D.a).card ≤ n → (D.es.image D.b).card ≤ n → (D.es.image D.c).card ≤ n →
  n^2 ≤ j*D.es.card → SweepLaw D n j A g

end Erdos104.F96SupportLift
end
