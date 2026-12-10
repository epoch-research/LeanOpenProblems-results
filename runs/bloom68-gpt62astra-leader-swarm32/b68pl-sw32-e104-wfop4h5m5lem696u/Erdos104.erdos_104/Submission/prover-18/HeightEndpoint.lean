import Submission.RowCarrier

/-! # Uniformly high actual chords with negligible corrected gains force dense bilinear support -/

open Filter
namespace Erdos104.HeightEndpoint
open GainDerivative GlobalRecords RowField RowCarrier ExternalRectangle SectionRectangle ExactCarrier
universe u
variable {N : Type u} {P Q K : N → Type u} [∀ n,Field (K n)] [∀ n,CharZero (K n)]
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- All true pairs in the observed rectangle satisfy a pointwise condition. -/
def All {P Q : Type*} (A : Finset P) (B : Finset Q) (E R : P → Q → Prop) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, E x y → R x y

/-- Exact split-distance law at one labeled pair; `t` is the multiplicative gain after
removing the ratio of the two unary site gauges. -/
def TrueGain {F : Type*} [Field F] (p q : Site F) (t : F) : Prop :=
  let u := p.g/q.g*t
  p.g≠0 ∧ q.g≠0 ∧ t≠0 ∧ (p.z-q.z)*(p.w-q.w)=2-u-u⁻¹

def data {F : Type*} [Field F] (p q : Site F) := (p.z-q.z)*(p.w-q.w)

def packed (p : ∀ n,P n → Site (K n)) (x : ∀ n,P n) : Site (∀ n,K n) :=
  ⟨fun n ↦ (p n (x n)).z,fun n ↦ (p n (x n)).w,fun n ↦ (p n (x n)).g⟩

/-- The height and density frontier *on arbitrary varying finite rows*, before singular
specialization to an ordinary real pose. All maps, unit gains, and high guards in the input
are ordinary rowwise quantities. Output counts only original marked pairs. -/
theorem rows (U : Ultrafilter N) (E : ∀ n,P n → Q n → Prop)
    (A : Roster P) (B : Roster Q) [∀ n, Nonempty (P n)] [∀ n, Nonempty (Q n)]
    (p : ∀ n,P n → Site (K n)) (q : ∀ n,Q n → Site (K n))
    (hp : Diffuse U A p) (hq : Diffuse U B q)
    (d : ℕ) (hd : 0<d) (density : ∀ᶠ n in U, (A n).card*(B n).card ≤ d*(pairs (E n) (A n) (B n)).card)
    (h : ∀ n,K n → G) (rh : ∀ n,HeightCut.Rules (h n)) (H : N → G) (hH : ∀ᶠ n in U,0≤H n)
    (t : ∀ n,P n → Q n → K n) (b : ℕ)
    (eqn : ∀ᶠ n in U, All (A n) (B n) (E n) (fun x y ↦ TrueGain (p n x) (q n y) (t n x y)))
    (high : ∀ᶠ n in U, All (A n) (B n) (E n) (fun x y ↦ H n < b • h n (data (p n x) (q n y))))
    (low : ∀ m : ℕ, ∀ᶠ n in U, All (A n) (B n) (E n) (fun x y ↦ m • h n (t n x y) ≤ H n))
    [HasLaw (Over (Ext U K))] : Supported U E A B p q := by
  let F := Ext U K
  let φ : RowField.Ring U K →+* Over F := (diag F).comp (algebraMap (RowField.Ring U K) F)
  let pl x := (packed p x).map (RowField.lift U)
  let ql x := (packed q x).map (RowField.lift U)
  obtain ⟨a,b',ha,hb,hk⟩ := all_sites F (base U h rh H hH)
  apply of_records U E A B p q hp hq d hd density φ (a∘pl) (b'∘ql)
  · intro x j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (ha _).1
    · obtain rfl := Finset.mem_singleton.mp hj
      exact (ha _).2
  · intro x j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (hb _).1
    · obtain rfl := Finset.mem_singleton.mp hj
      exact (hb _).2
  · intro x hx y hy hed
    apply hk
    have applyAll {R : ∀ n,P n → Q n → Prop} (hR : ∀ᶠ n in U, All (A n) (B n) (E n) (R n)) :
        ∀ᶠ n in U,R n (x n) (y n) := by
      filter_upwards [hx,hy,hed,hR] with n ha hb he hr
      exact hr _ ha _ hb he
    have hh := applyAll eqn
    exact RowField.good U h rh H hH (packed p x) (packed q y) (fun n ↦ t n (x n) (y n)) b
      (hh.mono (fun _ h ↦ h.1)) (hh.mono (fun _ h ↦ h.2.1)) (hh.mono (fun _ h ↦ h.2.2.1))
      (fun m ↦ applyAll (low m)) (applyAll high) (hh.mono (fun _ h ↦ h.2.2.2))

end Erdos104.HeightEndpoint
