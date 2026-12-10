import Submission.SectionRectangle
import Submission.GlobalRecords
import Submission.ExactCarrier
import Submission.RowSnapshot

/-! # From complete five-record rectangles to positive-density supports in actual rows -/
namespace Erdos104.RowCarrier
open Filter Finset GainDerivative RowField SectionRectangle MarkSections ExternalRectangle ExactCarrier
universe u
noncomputable section
attribute [local instance] Classical.propDecidable
variable {N : Type u} {P Q K : N → Type u} [∀ n,Field (K n)]

/-- Split coordinates of sites by their index in the five-record. -/
def tag {F : Type*} (j : Fin 5) (p : Site F) : F := if j=0 then p.z else p.w

/-- A growing roster with distinct first and second field coordinates on actual labels. -/
structure Diffuse (U : Ultrafilter N) (A : Roster P) (p : ∀ n,P n → Site (K n)) : Prop where
  grow : Tendsto (fun n ↦ (A n).card) U atTop
  sep : ∀ᶠ n in U, ∀ j ∈ ({0,1} : Finset (Fin 5)), Set.InjOn (fun x ↦ tag j (p n x)) (A n)

/-- Almost every original row admits a nonzero bilinear form supporting a common
positive fraction of all possible pairs *on actual marked edges*. -/
def Supported (U : Ultrafilter N) (E : ∀ n,P n → Q n → Prop) (A : Roster P) (B : Roster Q)
    (p : ∀ n,P n → Site (K n)) (q : ∀ n,Q n → Site (K n)) : Prop :=
  ∃ m : ℕ, ∀ᶠ n in U, ∃ c : Fin 4 → K n, c ≠ 0 ∧ (A n).card*(B n).card ≤
    m*((pairs (E n) (A n) (B n)).filter (fun e ↦
      quad c (p n e.1).z (p n e.1).w=0 ∧ quad c (q n e.2).z (q n e.2).w=0)).card

lemma dot_quad {F : Type*} [Field F] (c : Fin 4 → F) (z w : F) :
    ∑ a, quadRow z w a * c a = quad c z w := by
  rw [Fin.sum_univ_four]; dsimp [quad,quadRow]; ring

lemma lift_quad {J : N → Type u} {L : Type u} [Field L] (U : Ultrafilter N)
    (φ : RowField.Ring U K →+* L) (p : ∀ n,J n → Site (K n)) (e : ∀ n,J n) (a : Fin 4) :
    φ (RowField.mk U (fun n ↦ quadRow (p n (e n)).z (p n (e n)).w a)) =
      quadRow (φ (RowField.mk U (fun n ↦ (p n (e n)).z))) (φ (RowField.mk U (fun n ↦ (p n (e n)).w))) a := by
  fin_cases a
  · change φ (RowField.mk U ((fun n ↦ (p n (e n)).z)*(fun n ↦ (p n (e n)).w))) = _
    simp [quadRow]
  · rfl
  · rfl
  · change φ (RowField.mk U 1) = 1
    simp

/-- The purely combinatorial-to-field endpoint. The common-carrier law is invoked
only on one entire rectangle, retaining the observed mark type and all original tags. -/
theorem of_records (U : Ultrafilter N) (E : ∀ n,P n → Q n → Prop)
    (A : Roster P) (B : Roster Q) [∀ n,Nonempty (P n)] [∀ n,Nonempty (Q n)]
    (p : ∀ n,P n → Site (K n)) (q : ∀ n,Q n → Site (K n))
    (hp : Diffuse U A p) (hq : Diffuse U B q)
    (d : ℕ) (hd : 0<d) (density : ∀ᶠ n in U, (A n).card*(B n).card ≤ d*(pairs (E n) (A n) (B n)).card)
    {L : Type u} [Field L] [HasLaw L] (φ : RowField.Ring U K →+* L)
    (a : (∀ n,P n) → Fin 5 → L) (b : (∀ n,Q n) → Fin 5 → L)
    (hx : ∀ x j, j ∈ ({0,1} : Finset (Fin 5)) → a x j=φ (RowField.mk U (fun n ↦ tag j (p n (x n)))))
    (hy : ∀ y j, j ∈ ({0,1} : Finset (Fin 5)) → b y j=φ (RowField.mk U (fun n ↦ tag j (q n (y n)))))
    (good : ∀ x ∈ Members U A, ∀ y ∈ Members U B, Linked U E x y →
        residual (a x) (b y)=0 ∧ logGap (a x) (b y)≠0) : Supported U E A B p q := by
  classical
  let D := (2*d)*(4*d)^(rank+1)
  obtain ⟨X,Y,hsub,hm,hres⟩ := SectionRectangle.rectangle U E a b A B d hd
    (hq.grow.eventually_gt_atTop 0) density (fun x h y h' he ↦ (good x h y h' he).1)
  let F n := pairs (E n) (X n) (Y n)
  have hmass : ∀ᶠ n in U, (A n).card*(B n).card ≤ D*(F n).card := hm
  have hpos : ∀ᶠ n in U, 0 < (F n).card := by
    filter_upwards [hmass,hp.grow.eventually_gt_atTop 0,hq.grow.eventually_gt_atTop 0] with n hn h1 h2
    by_contra! hz
    rw [show (F n).card=0 by omega,mul_zero] at hn
    exact (Nat.mul_pos h1 h2).not_ge hn
  let M := MarkSections.law U F hpos
  let T := (n : N) → P n × Q n
  let xs (e : T) := fun n ↦ (e n).1
  let ys (e : T) := fun n ↦ (e n).2
  have obs : ∀ᶠ e : T in (M.V : Filter T), xs e ∈ Members U X ∧ ys e ∈ Members U Y ∧ Linked U E (xs e) (ys e) :=
    (show ∀ᶠ e : T in (M.V : Filter T), ∀ᶠ n in U, e n ∈ F n from M.observed).mono (fun e he ↦
      ⟨he.mono (fun _ h ↦ (mem_pairs.mp h).1.1),he.mono (fun _ h ↦ (mem_pairs.mp h).1.2),he.mono (fun _ h ↦ (mem_pairs.mp h).2)⟩)
  obtain ⟨e₀,hp₀,hq₀,_⟩ := obs.exists
  let u (e : T) : Members U X := if hh : xs e ∈ Members U X then ⟨xs e,hh⟩ else ⟨xs e₀,hp₀⟩
  let v (e : T) : Members U Y := if hh : ys e ∈ Members U Y then ⟨ys e,hh⟩ else ⟨ys e₀,hq₀⟩
  have valH : ∀ᶠ e : T in (M.V : Filter T), (u e).val=xs e ∧ (v e).val=ys e :=
    obs.mono fun e hh ↦ by simp [u,v,hh.1,hh.2.1]
  have sub n : F n ⊆ (A n) ×ˢ (B n) := fun e he ↦ Finset.mem_product.mpr
    ⟨(hsub n).1 (mem_pairs.mp he).1.1,(hsub n).2 (mem_pairs.mp he).1.2⟩
  have ha (j : Fin 5) (hj : j ∈ ({0,1}:Finset (Fin 5))) :
      Tendsto (fun e ↦ a (u e).val j) (M.V : Filter T) cofinite := by
    apply le_cofinite_iff_eventually_ne.mpr
    intro c
    have tiny (t : ∀ n,K n) := fiber_tiny U (D:=D) hmass
      (hp.sep.mono (fun n hn ↦ fiber_bound _ _ _ (sub n) _ (hn j hj) (t n)))
      hp.grow (hq.grow.eventually_gt_atTop 0)
    have esc := Ultrafilter.eventually_not.mpr (MarkSections.escapes M φ
      (fun n e ↦ tag j (p n e.1)) tiny c)
    exact (valH.and esc).mono (fun e ⟨hh,he⟩ ↦ by change a (u e).val j ≠ c; rwa [hh.1,hx _ _ hj])
  have hb (j : Fin 5) (hj : j ∈ ({0,1}:Finset (Fin 5))) :
      Tendsto (fun e ↦ b (v e).val j) (M.V : Filter T) cofinite := by
    apply le_cofinite_iff_eventually_ne.mpr
    intro c
    have hm' : ∀ᶠ n in U, (B n).card*(A n).card ≤ D*(F n).card := by simpa only [mul_comm (B _).card (A _).card] using hmass
    have tiny (t : ∀ n,K n) := fiber_tiny U (D:=D) hm'
      (hq.sep.mono (fun n hn ↦ fiber_bound' _ _ _ (sub n) _ (hn j hj) (t n)))
      hq.grow (hp.grow.eventually_gt_atTop 0)
    have esc := Ultrafilter.eventually_not.mpr (MarkSections.escapes M φ
      (fun n e ↦ tag j (q n e.2)) tiny c)
    exact (valH.and esc).mono (fun e ⟨hh,he⟩ ↦ by change b (v e).val j ≠ c; rwa [hh.2,hy _ _ hj])
  have gap : ∀ᶠ e : T in (M.V : Filter T), a (u e).val 4 ≠ b (v e).val 4 := by
    filter_upwards [obs,valH] with e ⟨h₁,h₂,hE⟩ ⟨hu,hv⟩
    change a (u e).val 4 ≠ b (v e).val 4
    rw [hu,hv]
    have h := good _ (h₁.mono fun n hn ↦ (hsub n).1 hn) _ (h₂.mono fun n hn ↦ (hsub n).2 hn) hE
    exact sub_ne_zero.mp h.2
  obtain ⟨c,hc,hits⟩ := HasLaw.common M.V u v (fun j x ↦ a x.val j) (fun j y ↦ b y.val j) ha hb
    (fun x y ↦ sub_eq_zero.mp (hres x x.prop y y.prop)) gap.frequently
  let s (n : N) (e : P n × Q n) (r : Bool) := if r then p n e.1 else q n e.2
  let ft (n : N) (e : P n × Q n) (r : Bool) := quadRow (s n e r).z (s n e r).w
  have eqs : ∀ᶠ e : T in (M.V : Filter T), ∀ r, ∑ i, φ (RowField.mk U (fun n ↦ ft n (e n) r i))*c i=0 := by
    filter_upwards [valH,hits] with e ⟨hu,hv⟩ ⟨hc1,hc2⟩ r
    have hza := hx (xs e) 0 (by simp)
    have hwa := hx (xs e) 1 (by simp)
    have hzb := hy (ys e) 0 (by simp)
    have hwb := hy (ys e) 1 (by simp)
    simp only [tag,if_true,one_ne_zero,if_false] at hza hwa hzb hwb
    change quad c (a (u e).val 0) (a (u e).val 1)=0 at hc1
    change quad c (b (v e).val 0) (b (v e).val 1)=0 at hc2
    cases r
    · change ∑ i, φ (RowField.mk U (fun n ↦ quadRow (q n (ys e n)).z (q n (ys e n)).w i))*c i=0
      rw [hv,hzb,hwb] at hc2
      simp_rw [lift_quad U φ q (ys e)]
      rwa [dot_quad]
    · change ∑ i, φ (RowField.mk U (fun n ↦ quadRow (p n (xs e n)).z (p n (xs e n)).w i))*c i=0
      rw [hu,hza,hwa] at hc1
      simp_rw [lift_quad U φ p (xs e)]
      rwa [dot_quad]
  obtain ⟨C,m,hm₂⟩ := MarkSections.support M φ ft hc eqs
  refine ⟨D*m,?_⟩
  filter_upwards [hmass,hm₂] with n hn ⟨hc',hm'⟩
  refine ⟨C n,hc',?_⟩
  rw [mul_assoc D m]
  apply hn.trans (Nat.mul_le_mul_left D (hm'.trans (Nat.mul_le_mul_left m (Finset.card_le_card ?_))))
  intro e he
  simp only [Finset.mem_filter] at he
  obtain ⟨hf,heq⟩ := he
  have ha' := heq true
  have hb' := heq false
  change ∑ i, quadRow (p n e.1).z (p n e.1).w i*C n i=0 at ha'
  change ∑ i, quadRow (q n e.2).z (q n e.2).w i*C n i=0 at hb'
  exact Finset.mem_filter.mpr ⟨mem_pairs.mpr ⟨Finset.mem_product.mp (sub n hf),(mem_pairs.mp hf).2⟩,
    by simpa only [dot_quad] using And.intro ha' hb'⟩

end
end Erdos104.RowCarrier
