import FormalConjecturesUtil
import Submission.SeedChart14


/-! Passing from an event template with three moving slots to a hereditary dense subpattern
with pinned polynomial coordinate formulas on a fixed collection of variables. -/
namespace Erdos101.TemplatePrep14
open Finset
open Erdos101.HeightCover14 Erdos101.SeedChart14
open MvPolynomial Matrix
open scoped Matrix
noncomputable section
variable {E V F C : Type*} [DecidableEq E] [DecidableEq V]

/-- Restrict to events whose entire moving support survives. -/
def keep (M : Finset E) (p : E → Finset V) (R : Finset V) := M.filter (fun e => p e ⊆ R)

/-- Delete low-degree moving labels. A single maximizing choice captures the entire pruning
iteration and uses an integer potential to avoid floor/ceil conventions. -/
theorem prune (M : Finset E) (p : E → Finset V) (T : Finset V) (K n : ℕ)
    (hT : T.card ≤ n) (hd : n^2 ≤ K*M.card) (hp : ∀e∈M, p e ⊆ T) :
    ∃ R ⊆ T, let Q := keep M p R
      n^2 ≤ 2*K*Q.card ∧ ∀ x∈R, n ≤ 2*K*(Q.filter fun e => x ∈ p e).card := by
  classical
  let a (R : Finset V) : ℤ := 2*(K:ℤ)*(keep M p R).card - (n:ℤ)*R.card
  obtain ⟨R,hRT,hmax⟩ := exists_max_image T.powerset a (powerset_nonempty T)
  refine ⟨R,mem_powerset.mp hRT,?_⟩
  dsimp only
  have eqT : keep M p T = M := filter_eq_self.mpr hp
  have h0 := hmax T (mem_powerset.mpr (Subset.rfl))
  dsimp only [a] at h0
  rw [eqT] at h0
  have ht' : (n:ℤ)*T.card ≤ (n:ℤ)^2 := by exact_mod_cast (show n*T.card ≤ n^2 by rw [sq]; gcongr)
  have hd' : (n:ℤ)^2 ≤ (K:ℤ)*M.card := by exact_mod_cast hd
  constructor
  · have hr' : (0:ℤ) ≤ (n:ℤ)*R.card := by positivity
    exact_mod_cast (show (n:ℤ)^2 ≤ 2*(K:ℤ)*(keep M p R).card by linarith)
  · intro x hx
    have hs := hmax (R.erase x) (mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp hRT)))
    have he : keep M p (R.erase x) = (keep M p R).filter (fun e => x ∉ p e) := by
      ext e
      simp only [keep,mem_filter]
      constructor
      · rintro ⟨hM,h⟩; exact ⟨⟨hM,h.trans (erase_subset ..)⟩,fun hx => notMem_erase x R (h hx)⟩
      · rintro ⟨⟨hM,h⟩,hn⟩; refine ⟨hM,fun y hy => mem_erase.mpr ⟨?_,h hy⟩⟩
        rintro rfl; exact hn hy
    have hc := card_filter_add_card_filter_not (s:=keep M p R) (fun e => x∈p e)
    have hr : (R.erase x).card+1=R.card := card_erase_add_one hx
    dsimp only [a] at hs
    rw [he] at hs
    have hp' : (((keep M p R).filter (fun e => x ∈ p e)).card:ℤ)+
        ((keep M p R).filter (fun e => x ∉ p e)).card = (keep M p R).card := by exact_mod_cast hc
    have hr' : ((R.erase x).card:ℤ)+1=R.card := by exact_mod_cast hr
    rw [←hr',←hp'] at hs
    exact_mod_cast (show (n:ℤ) ≤ 2*(K:ℤ)*((keep M p R).filter fun e => x∈p e).card by linarith)

/-- Event label as temporary static vertex. Distinct events may use the same actual static
point; this construction asks no injectivity of the static assignment. -/
def pack (p : E → Finset V) (e : E) : Finset (E ⊕ V) :=
  insert (.inl e) ((p e).image Sum.inr)

@[simp] lemma inl_mem_pack {p : E → Finset V} {x e : E} :
    Sum.inl x ∈ pack p e ↔ x=e := by simp [pack]
@[simp] lemma inr_mem_pack {p : E → Finset V} {x : V} {e : E} :
    Sum.inr x ∈ pack p e ↔ x∈p e := by simp [pack]

lemma pack_inj (p : E → Finset V) : Function.Injective (pack p) := by
  intro e f h
  exact inl_mem_pack.mp (h ▸ (inl_mem_pack.mpr (rfl : e=e)))

def pairUnique (M : Finset E) (p : E → Finset V) : Prop :=
  ∀ e∈M, ∀ f∈M, ∀ x∈p e, ∀ y∈p e, x≠y → x∈p f → y∈p f → e=f

def web (M : Finset E) (p : E → Finset V) (h3 : ∀e∈M,(p e).card=3)
    (hu : pairUnique M p) : Web (E ⊕ V) where
  sites := (M.image (pack p)).biUnion id
  edges := M.image (pack p)
  supported := fun e he x hx => mem_biUnion.mpr ⟨e,he,hx⟩
  four := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    rw [pack,card_insert_of_notMem (by simp),card_image_of_injective _ Sum.inr_injective,h3 e he]
  unique := by
    intro s hs t ht x y hxy hxs hys hxt hyt
    obtain ⟨e,he,rfl⟩ := mem_image.mp hs
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
    apply congrArg
    cases x with
    | inl a => exact (inl_mem_pack.mp hxs).symm.trans (inl_mem_pack.mp hxt)
    | inr x =>
      cases y with
      | inl a => exact (inl_mem_pack.mp hys).symm.trans (inl_mem_pack.mp hyt)
      | inr y =>
        exact hu e he f hf x (inr_mem_pack.mp hxs) y (inr_mem_pack.mp hys)
          (fun h => hxy (congrArg _ h)) (inr_mem_pack.mp hxt) (inr_mem_pack.mp hyt)

lemma star_web (M : Finset E) (p : E → Finset V) (h3 : ∀e∈M,(p e).card=3)
    (hu : pairUnique M p) (x : V) :
    (web M p h3 hu).star (.inr x) = (M.filter (fun e => x∈p e)).image (pack p) := by
  ext t
  simp only [web,Web.star,mem_filter,mem_image,and_assoc]
  constructor
  · rintro ⟨⟨e,he,rfl⟩,hx⟩; exact ⟨e,he,inr_mem_pack.mp hx,rfl⟩
  · rintro ⟨e,he,hx,rfl⟩; exact ⟨⟨e,he,rfl⟩,inr_mem_pack.mpr hx⟩

local notation "V3" R => (Fin 3 → R)

variable [Field F]
/-- Bounded moving reconstruction from event-indexed triples, keeping a positive density of
true events. Actual points are homogeneous and the public output still uses the actual
moving labels and copy index. The surviving min-degree property is retained as well. -/
theorem prepared (M : Finset E) (p : E → Finset V) (T : Finset V)
    (P : C → V → V3 F) (A : E → V3 F) (K n : ℕ) (hn : 4*(2*K)≤n) (hK : 0<K)
    (hT : T.card ≤ n) (hd : n^2 ≤ K*M.card) (hs : ∀e∈M, p e ⊆ T)
    (h3 : ∀ e∈M,(p e).card=3) (hu : pairUnique M p)
    (hz : ∀ c y, y∈T → P c y≠0)
    (hcol : ∀ c e, e∈M → ∀ y∈p e, ∀ z∈T, (P c z ⬝ᵥ A e ⨯₃ P c y=0 ↔ z∈p e)) :
    ∃ R⊆T, let Q := keep M p R
      n^2 ≤ 2*K*Q.card ∧ (∀x∈R, n≤2*K*(Q.filter (fun e => x∈p e)).card) ∧
      ∃ J : Finset (E⊕V), J⊆R.image Sum.inr ∧ J.card≤24*(2*K)^2 ∧
      ∀ x∈R, ∃ q, Encoded J (fun c => Sum.elim A (P c)) 4 (.inr x) q := by
  classical
  obtain ⟨R,hRT,hQ,hdeg⟩ := prune M p T K n hT hd hs
  let Q := keep M p R
  have hsub : Q⊆M := filter_subset ..
  have h3' : ∀e∈Q, (p e).card=3 := fun e he => h3 e (hsub he)
  have hu' : pairUnique Q p := fun e he f hf => hu e (hsub he) f (hsub hf)
  let G := web Q p h3' hu'
  let D : Finset (E⊕V) := R.image Sum.inr
  let Vals : C → (E⊕V) → V3 F := fun c => Sum.elim A (P c)
  let a := Function.extend (pack p) A (fun _ => 0)
  have ha (e:E) : a (pack p e)=A e := (pack_inj p).extend_apply ..
  have memD {x:V} : Sum.inr x∈D ↔ x∈R := by simp [D]
  obtain ⟨J,hJD,hJ,h⟩ := pinned_chart G D Vals a (2*K) n (by positivity) hn
    ((card_image_le).trans ((card_le_card hRT).trans hT)) (by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      rw [show G=web Q p h3' hu' by rfl,star_web,card_image_of_injective _ (pack_inj p)]
      exact hdeg x hx) (by
      intro t ht w hw
      obtain ⟨x,_,rfl⟩ := mem_image.mp ht
      obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp hw).1
      have hx := inr_mem_pack.mp (mem_filter.mp hw).2
      have hlarge : 1 < (p e).card := by rw [h3' e he]; decide
      obtain ⟨y,hy,hxy⟩ := exists_mem_ne hlarge x
      exact ⟨.inr y,memD.mpr ((mem_filter.mp he).2 hy),inr_mem_pack.mpr hy,fun h => hxy (Sum.inr.inj h)⟩) (by
      intro c y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact hz c x (hRT hx)) (by
      intro c t ht y hy hyD z hzD
      obtain ⟨e,he,rfl⟩ := mem_image.mp ht
      obtain ⟨x,_,rfl⟩ := mem_image.mp hyD
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hzD
      simpa only [Vals, Sum.elim_inr,ha,inr_mem_pack] using
        hcol c e (hsub he) x (inr_mem_pack.mp hy) w (hRT hw))
  exact ⟨R,hRT,hQ,hdeg,J,hJD,hJ,fun x hx => h (.inr x) (memD.mpr hx)⟩
end
end Erdos101.TemplatePrep14
#print axioms Erdos101.TemplatePrep14.prepared


namespace Erdos101.TemplatePrep14
open Finset MvPolynomial Matrix
open scoped Matrix
open Filter
open Erdos101.SeedChart14
noncomputable section
variable {E V F C S σ τ I : Type*} [DecidableEq V] [DecidableEq E]
local notation "V3" R => (Fin 3 → R)

/-- A simultaneous finite polynomial parametrization. Its rays are those actually present on
all copies; in particular tests on *products* of gains can be passed back to an actual copy. -/
structure Chart (F σ L C : Type*) [Field F] (P : C → L → V3 F) (d : ℕ) where
  seed : C → σ → F
  poly : L → Fin 3 → MvPolynomial σ F
  deg : ∀ x j, (poly x j).totalDegree ≤ d
  val_eq : ∀ x c, ∃ r : F, r ≠ 0 ∧ ∀ j, eval (seed c) (poly x j) = r * P c x j

/-- Put all coordinates on a fixed variable type, even when the actual seeds change between
templates. No vacant label needs to be chosen for padding. -/
theorem chart_of_encoded [Field F] {J : Finset S} {L : Type*} (P : C → S → V3 F)
    (x : L → S) (B d : ℕ) (h : J.card ≤ B)
    (hp : ∀ y:L, ∃ p, Encoded J P d (x y) p) :
    Nonempty (Chart F (Fin B × Fin 3) L C (fun c y => P c (x y)) d) := by
  classical
  let f : J × Fin 3 ↪ Fin B × Fin 3 :=
    (J.equivFin.toEmbedding.trans (Fin.castLEEmb h)).prodMap (.refl _)
  let g (c:C) (t:J × Fin 3) := P c t.1 t.2
  let s (c:C) := Function.extend f (g c) (fun _ => 0)
  have hs (c:C) : s c ∘ f = g c := Function.extend_comp f.injective ..
  choose q hq using hp
  refine ⟨⟨s, fun y j => rename f (q y j),fun y j => (totalDegree_rename_le ..).trans ((hq y).1 j),?_⟩⟩
  intro y c
  obtain ⟨r,hr,he⟩ := (hq y).2 c
  exact ⟨r,hr,fun j => by rw [eval_rename, hs]; exact congrFun he j⟩

/-- Scalar extension of the finite parametrization (for instance ℝ→ℂ), retaining the exact
ray identities on all actual copies and the same total degree. -/
def Chart.map {L : Type*} [Field F] {k : Type*} [Field k] (φ : F →+* k)
    {P : C → L → V3 F} {d : ℕ} (M : Chart F σ L C P d) :
    Chart k σ L C (fun c x j => φ (P c x j)) d where
  seed c := φ ∘ M.seed c
  poly x j := MvPolynomial.map φ (M.poly x j)
  deg x j := (Finset.sup_mono (support_map_subset φ (M.poly x j))).trans (M.deg x j)
  val_eq x c := by
    obtain ⟨r,hr,he⟩ := M.val_eq x c
    refine ⟨φ r, (map_ne_zero φ).mpr hr, fun j => ?_⟩
    rw [eval_map,← eval₂_comp,he,map_mul]

/-- The full finite preprocessing on event supports: keep dense entire triples, complexify
one fixed-size chart, keep the actual evaluations. -/
theorem prepared_chart (M : Finset E) (p : E → Finset V) (T : Finset V)
    (P : C → V → V3 ℝ) (A : E → V3 ℝ) (K n : ℕ) (hn : 4*(2*K)≤n) (hK : 0<K)
    (hT : T.card ≤ n) (hd : n^2 ≤ K*M.card) (hs : ∀e∈M, p e ⊆ T)
    (h3 : ∀e∈M, (p e).card = 3) (hu : pairUnique M p)
    (hz : ∀ c y, y∈T → P c y≠0)
    (hcol : ∀ c e, e∈M → ∀ y∈p e, ∀ z∈T, (P c z ⬝ᵥ A e ⨯₃ P c y=0 ↔ z∈p e)) :
    ∃ R ⊆ T, let Q := keep M p R
      n^2 ≤ 2*K*Q.card ∧ (∀x∈R, n≤2*K*(Q.filter (fun e => x∈p e)).card) ∧
      Nonempty (Chart ℂ (Fin (24*(2*K)^2) × Fin 3) R C (fun c x i => (P c x i : ℂ)) 4) := by
  classical
  obtain ⟨R,hRT,hQ,hdeg,J,_hJR,hJ,h⟩ := prepared M p T P A K n hn hK hT hd hs h3 hu hz hcol
  obtain ⟨Z⟩ := chart_of_encoded (fun c => Sum.elim A (P c)) (fun y:R => Sum.inr y.1)
    _ 4 hJ (fun y => h y y.2)
  exact ⟨R,hRT,hQ,hdeg,⟨Z.map Complex.ofRealHom⟩⟩

/-- From a joint real cap on points of a fixed moving label across copies to the complex cap.
Both parts of a hypothetical complex covector would be real annihilators. -/
theorem complex_cap {s : Finset C} (x : C → V3 ℝ)
    (h : ∀ c : V3 ℝ, c ≠ 0 → ∃ u ∈ s, ∑ j, c j * x u j ≠ 0) :
    ∀ c : V3 ℂ, c ≠ 0 → ∃ u ∈ s, ∑ j, c j * (x u j:ℂ) ≠ 0 := by
  classical
  intro c hc
  by_contra! hzero
  apply hc; funext j
  have both (L : V3 ℝ) (hL : ∀ u∈s, ∑ i, L i*x u i=0) : L = 0 := by
    by_contra ne; obtain ⟨u,hu,hn⟩ := h L ne; exact hn (hL u hu)
  have hr := both (fun i => (c i).re) (fun u hu => by simpa [Complex.mul_re] using congrArg Complex.re (hzero u hu))
  have hi := both (fun i => (c i).im) (fun u hu => by simpa [Complex.mul_im] using congrArg Complex.im (hzero u hu))
  exact Complex.ext (congrFun hr j) (congrFun hi j)

/-- Ray rescalings in the polynomial model do not change the complex cohyperplanarity tests. -/
theorem Chart.cap {L : Type*} {P : C → L → V3 ℝ} {d : ℕ}
    (M : Chart ℂ σ L C (fun c x j => (P c x j:ℂ)) d) (s : Finset C) (x:L)
    (h : ∀ c : V3 ℝ, c≠0 → ∃ u∈s, ∑ j, c j*P u x j ≠ 0) :
    ∀ c : V3 ℂ, c≠0 → ∃ u∈s, ∑ j, c j * eval (M.seed u) (M.poly x j) ≠0 := by
  intro c hc
  obtain ⟨u,hu,he⟩ := complex_cap _ h c hc
  obtain ⟨r,hr,hv⟩ := M.val_eq x u
  refine ⟨u,hu,?_⟩
  simpa only [hv,mul_left_comm (c _),←mul_sum] using mul_ne_zero hr he
end
end Erdos101.TemplatePrep14
#print axioms Erdos101.TemplatePrep14.prepared_chart
#print axioms Erdos101.TemplatePrep14.Chart.cap


/-! Uniform form of the per-template joint cap, in the exact filter interface
required by the two-tier motion germ. -/
namespace Erdos101.TemplatePrep14
open Finset Filter MvPolynomial
noncomputable section
variable {I σ : Type*} {d : ℕ} {L : I → Type*} {m : I → ℕ}
variable {P : ∀i, Fin (m i) → L i → Fin 3 → ℝ}


def seedPad (Z : (∀i, Chart ℂ σ (L i) (Fin (m i)) (fun c x j => (P i c x j : ℂ)) d)) (i:I) (u:ℕ) := if h:u < m i then (Z i).seed ⟨u,h⟩ else (0 : σ → ℂ)
def rowPoly (Z : (∀i, Chart ℂ σ (L i) (Fin (m i)) (fun c x j => (P i c x j : ℂ)) d)) (a : ∀i, L i) (j:Fin 3) (i:I) := (Z i).poly (a i) j

theorem uniform_cap (Z : (∀i, Chart ℂ σ (L i) (Fin (m i)) (fun c x j => (P i c x j : ℂ)) d)) (l : Filter I) (hm : Tendsto m l atTop)
    (hc : ∀i (a:L i) (t:Finset (Fin (m i))), t.card=5 →
      ∀ c : Fin 3 → ℝ, c≠0 → ∃u∈t, ∑ j, c j * P i u a j ≠0) :
    (∀ a j i, (rowPoly Z a j i).totalDegree ≤ d) ∧
    ∀ a (t : Finset ℕ), t.card=4+1 → ∀ᶠ i in l,
      ∀ c:Fin 3 → ℂ, c≠0 → ∃u∈t, ∑ j,c j * eval (seedPad Z i u) (rowPoly Z a j i) ≠0 := by
  classical
  refine ⟨fun a j i => (Z i).deg _ _,?_⟩
  intro a t hcard
  have hleg : ∀ᶠ i in l, ∀u∈t,u < m i :=
    (eventually_all_finset t).mpr (fun u _hu => hm.eventually (eventually_gt_atTop u))
  filter_upwards [hleg] with i hi
  let f : t ↪ Fin (m i) := ⟨fun u => ⟨u.1,hi u u.2⟩,fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩
  let S := t.attach.map f
  have hS : S.card=5 := by simpa [S] using hcard
  intro c hcz
  obtain ⟨u,hu,hv⟩ := (Z i).cap S (a i) (hc i _ _ hS) c hcz
  obtain ⟨⟨u,hu0⟩,_,rfl⟩ := mem_map.mp hu
  refine ⟨u,hu0,?_⟩
  rw [seedPad,dif_pos (hi u hu0)]
  exact hv
end
end Erdos101.TemplatePrep14
#print axioms Erdos101.TemplatePrep14.uniform_cap


/-! Converting the genuine Euclidean cap in a multicopy primary realization into the exact
finite ray tests. An event merely has to be collinear with four distinct actual sites. No
extra nonincidences or complexity bounds are assumed. -/
namespace Erdos101.TemplatePrep14
open EuclideanGeometry Finset Matrix
open scoped Matrix
noncomputable section
variable {V E C : Type*} [DecidableEq V] [DecidableEq E]

/-- Standard homogeneous representative of a genuine planar point. -/
def hom (x : ℝ²) : Fin 3 → ℝ := ![x 0,x 1,1]

lemma hom_ne (x : ℝ²) : hom x ≠ 0 := fun h => one_ne_zero (congrFun h 2)

private lemma cross_hom_ne {x y : ℝ²} (h : x≠y) : hom x ⨯₃ hom y ≠ 0 := by
  intro hz
  have h₀ := congrFun hz 0
  have h₁ := congrFun hz 1
  simp [hom,cross_apply] at h₀ h₁
  exact h (PiLp.ext fun i => by fin_cases i <;> dsimp <;> linarith)

lemma collinear_covector (S : Set ℝ²) (a : Fin 3 → ℝ) (ha : a≠0)
    (h : ∀ x∈S, a ⬝ᵥ hom x = 0) : Collinear ℝ S := by
  classical
  have he (x) (hx:x∈S) : a 0*x 0 + (a 1*x 1 + a 2) = 0 := by
    simpa [hom,dotProduct,Fin.sum_univ_succ] using h x hx
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  by_cases hb : a 1 ≠ 0
  · refine ⟨WithLp.toLp 2 ![0,-a 2/a 1],WithLp.toLp 2 ![1,-a 0/a 1],fun x hx => ⟨x 0,?_⟩⟩
    apply PiLp.ext; intro i; fin_cases i
    · change x 0 = x 0 * 1 + 0; ring
    · change x 1 = x 0 * (-a 0/a 1) + (-a 2/a 1)
      field_simp; linarith [he x hx]
  · have hb' : a 1=0 := not_ne_iff.mp hb
    by_cases hf : a 0≠0
    · refine ⟨WithLp.toLp 2 ![-a 2/a 0,0],WithLp.toLp 2 ![0,1],fun x hx => ⟨x 1,?_⟩⟩
      apply PiLp.ext; intro i; fin_cases i
      · change x 0 = x 1*0 + (-a 2/a 0)
        have hh := he x hx; rw [hb'] at hh
        field_simp; linarith
      · change x 1 = x 1*1+0; ring
    · have hf' : a 0=0 := not_ne_iff.mp hf
      refine ⟨0,0,fun x hx => False.elim (ha ?_)⟩
      have hh := he x hx
      rw [hb',hf'] at hh
      funext i; fin_cases i <;> simp_all

lemma dot_cross_collinear {S : Set ℝ²} (h : Collinear ℝ S) {a b z : ℝ²}
    (ha : a∈S) (hb : b∈S) (hz : z∈S) : hom z ⬝ᵥ hom a ⨯₃ hom b = 0 := by
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem ha).mp h
  obtain ⟨r,hr⟩ := hv b hb
  obtain ⟨s,hs⟩ := hv z hz
  rw [hr,hs]
  simp [dotProduct,hom,cross_apply,Fin.sum_univ_succ, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply] <;> ring

/-- All actual points on the homogeneous line of an event are precisely the four in it. -/
theorem real_trace {S : Set ℝ²} (hcap : NonCollinearFor 5 S) (H : Finset ℝ²)
    (hsub : ↑H ⊆ S) (h4 : H.card=4) (hline : Collinear ℝ (H:Set ℝ²)) {a b z:ℝ²}
    (ha : a∈H) (hb:b∈H) (hne:a≠b) (hz:z∈S) :
    hom z ⬝ᵥ hom a ⨯₃ hom b = 0 ↔ z∈H := by
  classical
  refine ⟨?_,fun hx => dot_cross_collinear hline ha hb hx⟩
  intro hzero
  by_contra hmiss
  let N := insert z H
  have hNs : ↑N ⊆ S := by simpa only [N,coe_insert,Set.insert_subset_iff] using And.intro hz hsub
  have hNc : (N : Set ℝ²).ncard=5 := by simp only [N,Set.ncard_coe_finset]; rw [card_insert_of_notMem hmiss,h4]
  apply hcap N hNs N.finite_toSet hNc
  apply collinear_covector _ _ (cross_hom_ne hne)
  intro x hx
  rw [dotProduct_comm]
  rcases mem_insert.mp hx with rfl|hx
  · exact hzero
  · exact dot_cross_collinear hline ha hb hx

/-- Pointwise cap on genuine evaluations of a moving label across distinct copies. -/
theorem real_cap {S : Set ℝ²} (hcap : NonCollinearFor 5 S) (t : Finset C) (ht : t.card=5)
    (x : C → ℝ²) (hinj : Set.InjOn x t) (hs : ∀c∈t, x c∈S) :
    ∀ a : Fin 3 → ℝ, a≠0 → ∃c∈t, ∑ j, a j*hom (x c) j≠0 := by
  classical
  intro a ha
  by_contra! hn
  let N := t.image x
  have hns : (N : Set ℝ²) ⊆ S := by
    intro z hz; obtain ⟨i,hi,rfl⟩ := mem_image.mp hz; exact hs i hi
  apply hcap N hns N.finite_toSet (by simp only [N,Set.ncard_coe_finset]; rw [card_image_of_injOn hinj,ht])
  apply collinear_covector _ a ha
  intro z hz; obtain ⟨i,hi,rfl⟩ := mem_image.mp hz; exact hn i hi

end
end Erdos101.TemplatePrep14
#print axioms Erdos101.TemplatePrep14.real_trace
#print axioms Erdos101.TemplatePrep14.real_cap


/-! Complete finite preprocessing from actual colocations (three labelled moving positions,
one shared static point) and a globally capped real host. Distinct permutations representing
the same row are removed explicitly rather than assuming unordered-pair uniqueness. -/
namespace Erdos101.TemplatePrep14
open EuclideanGeometry Finset Matrix MvPolynomial
open scoped Matrix
noncomputable section
variable {V E C : Type*} [DecidableEq V] [DecidableEq E]

/-- Forget the order of the three moving roles. -/
def tri (r : E → Fin 3 → V) (e:E) := univ.image (r e)

lemma tri_card {r : E → Fin 3 → V} {e:E} (h : Function.Injective (r e)) : (tri r e).card=3 := by
  simp [tri, card_image_of_injective _ h]

/-- Thin to one event per moving triple, losing at most a factor 9. Only a *single* aligned
pair of moving roles need distinguish the input events. -/
theorem thin_triples (M : Finset E) (r : E → Fin 3 → V) (h : ∀e∈M, Function.Injective (r e))
    (hf : Set.InjOn (fun e => (r e 0,r e 1)) M) :
    ∃ N⊆M, Set.InjOn (tri r) N ∧ M.card ≤ 9*N.card := by
  classical
  let p := tri r
  let T := M.image p
  obtain ⟨N,hN,hp,hNT⟩ := exists_subset_injOn_image_eq_of_surjOn (M:Set E) T (f:=p) (by
    intro t ht; obtain ⟨e,he,rfl⟩ := mem_image.mp ht; exact ⟨e,he,rfl⟩)
  refine ⟨N,hN,hp,?_⟩
  have hn : N.card=T.card := by rw [← hNT,card_image_of_injOn hp]
  rw [hn]
  have hsum : ∑ t∈T, (M.filter (fun e => p e=t)).card = M.card := by
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr (fun e he => mem_image_of_mem _ he)]
  calc
    M.card = _ := hsum.symm
    _ ≤ ∑ _∈T, 9 := by
      apply sum_le_sum; intro t ht
      have hc : t.card=3 := by obtain ⟨e,he,rfl⟩ := mem_image.mp ht; exact tri_card (h e he)
      calc
        _ ≤ (t ×ˢ t).card := by
          apply card_le_card_of_injOn (fun e => (r e 0,r e 1))
          · intro e he
            change (r e 0,r e 1) ∈ t ×ˢ t
            rw [mem_product,←(mem_filter.mp he).2]
            exact ⟨mem_image_of_mem _ (mem_univ 0),mem_image_of_mem _ (mem_univ 1)⟩
          · exact hf.mono (filter_subset ..)
        _ = _ := by rw [card_product,hc]
    _ = _ := by simp [Nat.mul_comm]

/-- Four actual picture points of one event in one copy, with the static pivot included. -/
def picture (p : E → Finset V) (A : E→ℝ²) (X : C→V→ℝ²) (c:C) (e:E) :=
  insert (A e) ((p e).image (X c))

def JointInjective (X : C→V→ℝ²) (T : Finset V) : Prop :=
  ∀ c c' x, x∈T → ∀y, y∈T → X c x = X c' y → c=c' ∧ x=y

variable (M : Finset E) (r : E → Fin 3 → V) (T : Finset V) (A : E → ℝ²) (X : C → V → ℝ²)
    (S : Set ℝ²)

/-- The public real geometric input consists solely of collinearity of the listed quadruples
and a cap/injectivity on the original point set. No exact projective traces are postulated. -/
structure Pictures : Prop where
  supported : ∀e∈M, tri r e ⊆ T
  distinct : ∀e∈M, Function.Injective (r e)
  cap : NonCollinearFor 5 S
  joint : JointInjective X T
  pivot : ∀e∈M, A e∈S
  moving : ∀c z,z∈T → X c z∈S
  separate : ∀e∈M, ∀c z,z∈T → X c z≠A e
  line : ∀c e, e∈M → Collinear ℝ (picture (tri r) A X c e : Set ℝ²)

variable {M r T A X S}

private lemma Pictures.pinject (h : Pictures M r T A X S) (c:C) : Set.InjOn (X c) (T:Set V) :=
  fun x hx y hy hxy => (h.joint c c x hx y hy hxy).2

private lemma Pictures.picture_sub (h : Pictures M r T A X S) (c:C) (e:E) (he:e∈M) :
    (picture (tri r) A X c e : Set ℝ²) ⊆ S := by
  intro z hz; rcases mem_insert.mp hz with rfl | hz
  · exact h.pivot e he
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz; exact h.moving c x (h.supported e he hx)

private lemma Pictures.picture_four (h : Pictures M r T A X S) (c:C) (e:E) (he:e∈M) :
    (picture (tri r) A X c e).card = 4 := by
  classical
  rw [picture, card_insert_of_notMem,card_image_of_injOn ((h.pinject c).mono (h.supported e he)),
    tri_card (h.distinct e he)]
  intro hn; obtain ⟨x,hx,hx'⟩ := mem_image.mp hn; exact h.separate e he c x (h.supported e he hx) hx'

private lemma Pictures.mem_picture (h : Pictures M r T A X S) (c:C) {e:E} (he:e∈M) {x:V}
    (hx:x∈T) : X c x ∈ picture (tri r) A X c e ↔ x∈tri r e := by
  constructor
  · intro hi; obtain hh|hh := mem_insert.mp hi
    · exact (h.separate e he c x hx hh).elim
    · obtain ⟨y,hy,heq⟩ := mem_image.mp hh
      exact (h.pinject c (h.supported e he hy) hx heq) ▸ hy
  · exact fun hx => mem_insert_of_mem (mem_image_of_mem _ hx)

/-- Compute the pinned read's exact determinant trace from four actual incidences. -/
theorem Pictures.row_trace (h : Pictures M r T A X S) (c:C) {e:E} (he:e∈M) {x z:V}
    (hx : x∈tri r e) (hz : z∈T) :
    hom (X c z) ⬝ᵥ hom (A e) ⨯₃ hom (X c x)=0 ↔ z∈tri r e :=
  (real_trace h.cap _ (h.picture_sub c e he) (h.picture_four c e he) (h.line c e he)
    (mem_insert_self ..) ((h.mem_picture c he (h.supported e he hx)).mpr hx)
    (h.separate e he c x (h.supported e he hx)).symm (h.moving c z hz)).trans (h.mem_picture c he hz)

/-- Shared unordered moving pair determines the whole triple in a capped picture, even if
its two shared positions occur with different roles on the two events. -/
theorem Pictures.same_support (h : Pictures M r T A X S) (c:C) {e f:E} (he:e∈M) (hf:f∈M)
    {x y:V} (hx:x∈tri r e) (hy:y∈tri r e) (hn:x≠y) (hx':x∈tri r f) (hy':y∈tri r f) :
    tri r e = tri r f := by
  have hxT := h.supported e he hx
  have hyT := h.supported e he hy
  have hne := (h.pinject c).ne hxT hyT hn
  have one {e f:E} (he:e∈M) (hf:f∈M) (hx:x∈tri r e) (hy:y∈tri r e)
      (hx':x∈tri r f) (hy':y∈tri r f) : tri r e ⊆ tri r f := by
    intro z hz
    have hzT := h.supported e he hz
    have heq := dot_cross_collinear (h.line c e he) ((h.mem_picture c he hxT).mpr hx)
      ((h.mem_picture c he hyT).mpr hy) ((h.mem_picture c he hzT).mpr hz)
    exact (h.mem_picture c hf hzT).mp ((real_trace h.cap _ (h.picture_sub c f hf) (h.picture_four c f hf)
      (h.line c f hf) ((h.mem_picture c hf hxT).mpr hx') ((h.mem_picture c hf hyT).mpr hy')
      hne (h.moving c z hzT)).mp heq)
  exact Subset.antisymm (one he hf hx hy hx' hy') (one hf he hx' hy' hx hy)

/-- An actual dense event set with many globally disjoint copies gives all finite inputs to
the bounded-complexity motion theorem on a hereditary dense subtemplate. -/
theorem primary_model [Nonempty C] (h : Pictures M r T A X S)
    (hpair : Set.InjOn (fun e => (r e 0,r e 1)) M)
    (K n : ℕ) (hK:0<K) (hn : 4*(2*(9*K))≤n) (hT:T.card≤n) (hd:n^2≤K*M.card) :
    ∃ Q ⊆ M, ∃ R ⊆ T, n^2 ≤ 2*(9*K)*Q.card ∧ (∀e∈Q, tri r e ⊆ R) ∧
      (∀x∈R, n≤2*(9*K)*(Q.filter (fun e => x∈tri r e)).card) ∧
      Nonempty (Chart ℂ (Fin (24*(2*(9*K))^2) × Fin 3) R C (fun c x j => (hom (X c x) j:ℂ)) 4) ∧
      (∀ t : Finset C, t.card=5 → ∀x∈R, ∀a:Fin 3→ℝ, a≠0 → ∃u∈t, ∑ j,a j*hom (X u x) j≠0) := by
  classical
  obtain ⟨N,hN,hin,hsize⟩ := thin_triples M r h.distinct hpair
  have hu : pairUnique N (tri r) := fun e he f hf x hx y hy hn hx' hy' =>
    hin he hf (h.same_support (Classical.arbitrary C) (hN he) (hN hf) hx hy hn hx' hy')
  have hd' : n^2≤(9*K)*N.card := by
    calc
      _ ≤ _ := hd
      _ ≤ K*(9*N.card) := Nat.mul_le_mul_left _ hsize
      _ = _ := by ring
  obtain ⟨R,hRT,hq,hdeg,hZ⟩ := prepared_chart N (tri r) T (fun c x => hom (X c x))
    (fun e => hom (A e)) (9*K) n hn (by positivity) hT hd' (fun e he => h.supported e (hN he))
    (fun e he => tri_card (h.distinct e (hN he))) hu (fun c x _ => hom_ne _) (fun c _ he _ hx _ hz =>
      h.row_trace c (hN he) hx hz)
  refine ⟨keep N (tri r) R,(filter_subset ..).trans hN,R,hRT,hq,fun e he => (mem_filter.mp he).2,
    hdeg,hZ,?_⟩
  intro t ht x hx
  exact real_cap h.cap t ht (fun c => X c x) (fun _ _ _ _ he => (h.joint _ _ x (hRT hx) x (hRT hx) he).1)
    (fun c _ => h.moving c x (hRT hx))
/-- Pull back true-real host data along the joint mover-label embedding of the multicopy
extraction (`Blocks25.Copies.recode`). This interface only uses `.realizes` and actual
occurrences. In particular, it does not require an inverse geometric chart on unused lines. -/
theorem pictures_of_realizes {H : Type*} [Nonempty C] (N : Finset H) (a : H→ℝ²) (b : H→Fin 3→ℝ²)
    (M : Finset E) (r : E→Fin 3→V) (T : Finset V) (A : E→ℝ²) (χ : C × V ↪ ℝ²) (S : Set ℝ²)
    (hocc : ∀x, x∈T ↔ ∃ e∈M, ∃j, r e j=x)
    (hdec : ∀ c e, e∈M → ∃h∈N, a h=A e ∧ ∀j, b h j=χ (c,r e j))
    (hcap : NonCollinearFor 5 S) (hA : ∀h∈N, a h∈S) (hB : ∀h∈N,∀j,b h j∈S)
    (hsep : ∀h∈N,∀h'∈N,∀j,b h' j≠a h)
    (hinj : ∀h∈N,Function.Injective (b h))
    (hl : ∀h∈N, Collinear ℝ (insert (a h) (Set.range (b h)))) :
    Pictures M r T A (fun c x => χ (c,x)) S := by
  classical
  let c0 := Classical.arbitrary C
  have hs {x e} (he:e∈M) (hx:x∈tri r e) : x∈T := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact (hocc _).mpr ⟨e,he,j,rfl⟩
  refine ⟨fun e he x hx => hs he hx, ?_, hcap,?_,?_,?_,?_,?_⟩
  · intro e he i j h
    obtain ⟨u,hu,_,hub⟩ := hdec c0 e he
    apply hinj u hu; simp only [hub,h]
  · intro c c' x _ y _ hh
    have eq := χ.injective hh
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  · intro e he; obtain ⟨u,hu,ha,_⟩ := hdec c0 e he; rw [←ha]; exact hA u hu
  · intro c x hx; obtain ⟨e,he,j,rfl⟩ := (hocc x).mp hx
    obtain ⟨u,hu,_,hub⟩ := hdec c e he; rw [←hub]; exact hB u hu j
  · intro e he c x hx; obtain ⟨f,hf,j,rfl⟩ := (hocc x).mp hx
    obtain ⟨u,hu,ha,_⟩ := hdec c e he
    obtain ⟨v,hv,_,hb⟩ := hdec c f hf
    rw [←ha,←hb]; exact hsep u hu v hv j
  · intro c e he; obtain ⟨u,hu,ha,hb⟩ := hdec c e he
    apply (hl u hu).subset
    intro z hz; obtain rfl|hz := mem_insert.mp hz
    · exact Or.inl ha.symm
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact Set.mem_insert_of_mem _ ⟨j,hb j⟩
end
end Erdos101.TemplatePrep14
#print axioms Erdos101.TemplatePrep14.primary_model
#print axioms Erdos101.TemplatePrep14.pictures_of_realizes

