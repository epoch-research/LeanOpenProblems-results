import Submission.ObservedSupport
import Submission.MidpointChart

/-!
# The actual uncentered-menu branch dichotomy

Combine the moving-midpoint rigid-line alternative and the constant-midpoint
centered-table alternative with the *same* density and degree budgets and on
subsets of the original records. In the constant alternative the table applies
to all three actual coordinates after translating each by `s/2`.
-/

noncomputable section
open Finset MvPolynomial
namespace Erdos104.PairedSupport
open ReflectedCarriers CarrierBridge MidpointChart
variable {k L I B C : Type*} [Field k] [Field L] [Algebra k L]

/-- One table with row index the degree of `σ z`, column index the degree of `z`. -/
def inTable {m : ℕ} (σ : L ≃+* L) (T : Fin m → Fin m → k) (z : L) : Prop :=
  (∑ a : Fin m, ∑ b : Fin m, algebraMap k L (T a b)*z^b.val*(σ z)^a.val)=0

/-- Fixed coefficient data in the original static field. The same table applies
on an entire true subarray at all three original positions, relative to `s/2`. -/
def Ground (W : Finset I) (σ : L ≃+* L) (s : L) (A B C : I → L) (D : ℕ) : Prop :=
  ∃ h : k, algebraMap k L h = s/2 ∧ ∃ T : Fin (6*D+4) → Fin (6*D+4) → k,
    (∃ i j, T i j ≠ 0) ∧ ∀ e∈W,
      inTable σ T (A e-s/2) ∧ inTable σ T (B e-s/2) ∧ inTable σ T (C e-s/2)

/-- Fixed finite observed rows, with the result of the generic menu and finite
pruning supplied at their true indices. The single reflected test is needed only
in the moving-sum alternative (`moving_observed`). -/
structure MenuRow (E : Finset I) (A : I → Fin 2 → k) (b : I → B) (c : I → C)
    (x x' : B → L) (y y' : C → L) (σ : L ≃+* L) (s : L) (n J κ D : ℕ)
    [DecidableEq k] [DecidableEq B] [DecidableEq C] where
  t₁ : Partner
  t₂ : Partner
  u : B → Entry k D
  w : C → Entry k D
  har : ∀ i∈E, algebraMap k L (A i 1)=σ (algebraMap k L (A i 0))
  hx : Set.InjOn x ↑(E.image b)
  hy : Set.InjOn y ↑(E.image c)
  hsb : ∀ i∈E, x (b i)+x' (b i)=s
  hsc : ∀ i∈E, y (c i)+y' (c i)=s
  hvb : ∀ i∈E, x (b i)≠x' (b i)
  hvc : ∀ i∈E, y (c i)≠y' (c i)
  hA : (E.image A).card≤n
  hB : (E.image b).card≤n
  hC : (E.image c).card≤n
  mass : n^2≤J*E.card
  static : ∀ e∈E, eval (A e) (u (b e)).val=0 ∧ eval (A e) (w (c e)).val=0
  ab : ∀ a b₀, (E.filter (fun i => A i=a ∧ b i=b₀)).card≤κ
  ac : ∀ a c₀, (E.filter (fun i => A i=a ∧ c i=c₀)).card≤κ
  test : let Z := fun z z' t => ![z,observed t z (σ z) z' (σ z')];
    ∀ i∈E, eval₂ (algebraMap k L) (Z (x (b i)) (x' (b i)) t₁) (u (b i)).val=0 ∧
      eval₂ (algebraMap k L) (Z (x' (b i)) (x (b i)) t₁) (u (b i)).val=0 ∧
      eval₂ (algebraMap k L) (Z (y (c i)) (y' (c i)) t₂) (w (c i)).val=0

omit [Algebra k L] in
private theorem candidate_observed (σ : L ≃+* L) (f : k →+* L) (P : MvPolynomial (Fin 2) k)
    (t : Partner) {z u : L}
    (h : eval₂ f ![z,observed t z (σ z) u (σ u)] P=0) : Candidate f P z (σ z) u (σ u) := by
  cases t with
  | actual => exact Or.inl h
  | reflected => exact Or.inr (Or.inl h)
  | corrected => exact Or.inr (Or.inr h)

omit [Algebra k L] in
private theorem test_of_assoc (f : k →+* L) {P Q : MvPolynomial (Fin 2) k} (x : Fin 2 → L) (h : Associated P Q) :
    eval₂ f x P=0 → eval₂ f x Q=0 := fun hP => zero_dvd_iff.mp <| hP ▸ (h.map (eval₂Hom f x)).dvd

variable [DecidableEq k] [DecidableEq B] [DecidableEq C] [CharZero L]
variable {E : Finset I} {A : I → Fin 2 → k} {b : I → B} {c : I → C} {x x' : B → L} {y y' : C → L}
variable {σ : L ≃+* L} {s : L} {n J κ D r : ℕ}

/-- For a ground-field midpoint, pass directly to a common bounded table on a
dense subset. No choice of a new point/center or a second placement is involved. -/
theorem constant_observed (R : MenuRow E A b c x x' y y' σ s n J κ D)
    (σ₀ : k ≃+* k) (compat : ∀ x, algebraMap k L (σ₀ x)=σ (algebraMap k L x))
    (hs : s∈Set.range (algebraMap k L)) (hJ : 0<J) (hκ : 0<κ) (hr : r=2*J*κ) (hbig : 4*r^2*D^2<n) :
    ∃ W ⊆ E, n^2≤8*J*r*W.card ∧ Ground (k:=k) W σ s (fun i => algebraMap k L (A i 0)) (x ∘ b) (y ∘ c) D := by
  let ι := algebraMap k L
  let _ : CharZero k := RingHom.charZero ι
  obtain ⟨s₀,hs₀⟩ := hs
  let h := s₀/2
  let g := σ₀ h
  have hs' : ι h=s/2 := by dsimp [h,ι]; rw [map_div₀,map_ofNat,hs₀]
  have h2 : s=2*ι h := by rw [hs']; ring
  have hg : ι g=σ (ι h) := compat _
  have h' : σ s=2*ι g := by rw [h2,map_mul,map_ofNat, hg]
  obtain ⟨p,W,hWE,hW,_,_,_,hh⟩ := extract E A b c R.u R.w hJ hκ hr hbig R.hA R.hB R.hC R.mass R.static R.ab R.ac
  let T := centered p.val h g D
  refine ⟨W,hWE,hW,h,hs', T, centered_ne p.2.1.ne_zero p.2.2 h g, fun e he => ?_⟩
  have claim (z : L) (hz : at₂ ι z (σ z) p.val=0 ∨ ∃ z' w', z+z'=2*ι h ∧ σ z+w'=2*ι g ∧ Candidate ι p.val z (σ z) z' w') :
      inTable σ T (z-s/2) := by
    simpa only [T,inTable,hg,hs',map_sub] using centered_eq ι p.2.2 h g hz
  have zero_a : at₂ ι (ι (A e 0)) (σ (ι (A e 0))) p.val=0 := by
    have heq : ![ι (A e 0),σ (ι (A e 0))] = ι ∘ A e := by
      ext i; fin_cases i
      · rfl
      · exact (R.har e (hWE he)).symm
    rw [at₂,heq,← MvPolynomial.eval_map,← MvPolynomial.map_eval, (hh _ he).1,map_zero]
  have cb (z u : L) (he : z+u=s) (t : Partner)
      (ht : eval₂ ι ![z,observed t z (σ z) u (σ u)] p.val=0) : inTable σ T (z-s/2) := by
    apply claim z (Or.inr ⟨u,σ u,he.trans h2,?_,candidate_observed σ ι p.val t ht⟩)
    rw [← map_add,he,h']
  have htest := R.test e (hWE he)
  exact ⟨claim _ (Or.inl zero_a),cb _ _ (R.hsb e (hWE he)) R.t₁ (test_of_assoc ι _ (hh _ he).2.1 htest.1),
    cb _ _ (R.hsc e (hWE he)) R.t₂ (test_of_assoc ι _ (hh _ he).2.2 htest.2.2)⟩

/-- One end-to-end finite branch theorem for the two quadratic discriminants:
shared genuine Galois-menu rows either lie in a true double-hit support, or all
admit the table after centering at a midpoint in the static field. -/
theorem observed_branch [IsAlgClosed k] (R : MenuRow E A b c x x' y y' σ s n J κ D)
    (σ₀ : k ≃+* k) (hσ : Function.Involutive σ)
    (compat : ∀ x, algebraMap k L (σ₀ x)=σ (algebraMap k L x))
    (hD : 2≤D) (hJ : 0<J) (hκ : 0<κ) (hr : r=2*J*κ) (hbig : 4*r^2*D^2<n) :
    ∃ W ⊆ E, n^2≤8*J*r*W.card ∧
      (Supported W σ (fun i => algebraMap k L (A i 0)) (x ∘ b) (y ∘ c) ∨
       Ground (k:=k) W σ s (fun i => algebraMap k L (A i 0)) (x ∘ b) (y ∘ c) D) := by
  by_cases hs : s∈Set.range (algebraMap k L)
  · obtain ⟨W,hWE,hW,hg⟩ := constant_observed R σ₀ compat hs hJ hκ hr hbig
    exact ⟨W,hWE,hW,Or.inr hg⟩
  · obtain ⟨W,hWE,hW,hp⟩ := moving_observed E A b c x x' y y' σ₀ σ hσ compat s hs R.t₁ R.t₂ R.har R.hx R.hy R.hsb R.hsc
      R.hvb R.hvc R.u R.w hD hJ hκ hr hbig R.hA R.hB R.hC R.mass R.static R.ab R.ac R.test
    exact ⟨W,hWE,hW,Or.inl hp⟩

end Erdos104.PairedSupport
