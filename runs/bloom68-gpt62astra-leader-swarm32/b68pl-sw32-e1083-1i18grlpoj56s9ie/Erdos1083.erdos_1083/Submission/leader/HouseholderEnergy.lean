import Submission.PacketClosure
import Submission.ActualAngularEnergy
import Submission.FrameBasisBlock

/-! # Hereditary translated ranks and the final ordered-segment energy

At orientation zero a Householder packet is the reflection of the translated
point `flip y - M x`.  Reflecting the target constants rather than the variable
frame lets us use the *same* orthogonal matrix in the point-rank estimate and
the angular-wall estimate. Over any infinite coefficient field these two
inputs give the directed root bound and hence physical pair energy. -/

noncomputable section
namespace Erdos1083.HouseholderEnergy
open MvPolynomial HouseholderWalls WallBasis
open scoped Finset BigOperators Matrix

variable {K : Type*} [Field K] {d : ℕ} {ι : Type*}

/-- Effect of a coordinate reflection on polynomials and on points. -/
def flipPol : MvPolynomial (Fin (d+1)) K →ₐ[K] MvPolynomial (Fin (d+1)) K :=
  bind₁ (Fin.cons (-X 0) (fun i ↦ X i.succ))

lemma eval_flipPol (x : Site d K) (p : MvPolynomial (Fin (d+1)) K) :
    eval x (flipPol p) = eval (flip x) p := by
  change eval₂Hom (RingHom.id K) x (bind₁ _ p) = _
  rw [eval₂Hom_bind₁]
  apply congrArg (fun x : Site d K ↦ eval x p)
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change eval x (-X 0) = -x 0
    simp
  · exact eval_X _

lemma degree_flipPol (p : MvPolynomial (Fin (d+1)) K) :
    (flipPol p).totalDegree ≤ p.totalDegree := by
  let g : Fin (d+1) → MvPolynomial (Fin (d+1)) K := Fin.cons (-X 0) (fun i ↦ X i.succ)
  have hg (i) : (g i).totalDegree ≤ 1 := Fin.cases (by simp [g]) (fun j ↦ by simp [g]) i
  change (eval₂ C g p).totalDegree ≤ _
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro a ha
  calc
    _ ≤ (C (coeff a p) : MvPolynomial (Fin (d+1)) K).totalDegree +
        (∏ i ∈ a.support, g i ^ a i).totalDegree := totalDegree_mul _ _
    _ ≤ ∑ i ∈ a.support, a i := by
      rw [totalDegree_C,zero_add]
      refine (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      exact (totalDegree_pow ..).trans (by
        simpa only [mul_one] using Nat.mul_le_mul_left (a i) (hg i))
    _ ≤ _ := le_totalDegree ha

@[simp] theorem flip_ordinate_zero (x y : Site d K) :
    flip (ordinate (y-x) (y+x) 0) = flip y - x := by
  rw [ordinate_zero]; funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [HouseholderWalls.flip]; ring
  · simp [HouseholderWalls.flip,Fin.tail_def]

/-- The target coordinates as polynomials in the common orientation parameter. -/
def coords (w u : Site d K) (i : Fin (d+1)) : MvPolynomial (Fin d) K :=
  graphVar w u (.inr i)

lemma graph_eq (w u : Site d K) : PacketClosure.graph (coords w u) = restrict w u := by
  rw [PacketClosure.graph,restrict,← aeval_eq_bind₁]
  apply congrArg (fun g : Var d → MvPolynomial (Fin d) K ↦ aeval g)
  funext i; cases i <;> rfl

def proj (M : Matrix (Fin (d+1)) (Fin (d+1)) K) (x y : ι → Site d K) (z : ι) : Site d K :=
  flip (y z) - M *ᵥ (x z)

/-- Hereditary projected point-rank over the generic frame coefficient field.
The `flip` in `proj` is on constant target data and preserves all distances. -/
def PointRanks (U : Finset ι) (M : Matrix (Fin (d+1)) (Fin (d+1)) K)
    (x y : ι → Site d K) (k D : ℕ) : Prop :=
  ∀ V ⊆ U, V.card ≤ k * rankOn (proj M x y) V D

/-- Number of independent packets needed by the rank transfer. -/
def loss (d k : ℕ) : ℕ := k * (2*(d+1)+1)^d

theorem small_closure (U : Finset ι) (M : Matrix (Fin (d+1)) (Fin (d+1)) K)
    (x y : ι → Site d K) (k D : ℕ) (hr : PointRanks U M x y k D)
    (B Z : Finset ι) (hZ : Z ⊆ U)
    (hc : ∀ z ∈ Z, InClosure (fun t ↦ y t - M *ᵥ x t) (fun t ↦ y t + M *ᵥ x t) (2*D) B z) :
    Z.card ≤ loss d k * B.card := by
  classical
  let w := fun z ↦ y z - M *ᵥ x z
  let u := fun z ↦ y z + M *ᵥ x z
  let g := fun z ↦ coords (w z) (u z)
  have hlin (b : ι) (_ : b ∈ B) (j) : (g b j).totalDegree ≤ 1 := graphVar_degree _ _ _
  have hs : PacketClosure.SingleFrameSplit g U k D := by
    intro V hV
    obtain ⟨A,hA,hAcard,hi⟩ := exists_basis_block (proj M x y) V D
    choose p dp hp using fun j : A ↦ hi (fun i ↦ if i.val = j.val then 1 else 0)
    refine ⟨A,hA,hAcard.symm ▸ hr V hV,0,fun j ↦ flipPol (p j),fun j ↦ (degree_flipPol _).trans (dp j),?_⟩
    intro i j
    rw [eval_flipPol]
    have eqn : (fun h ↦ eval 0 (g i h)) = ordinate (w i) (u i) 0 :=
      funext fun h ↦ eval_graphVar (w i) (u i) 0 (Sum.inr h)
    rw [eqn]
    change eval (flip (ordinate (y i-M *ᵥ x i) (y i+M *ᵥ x i) 0)) _ = _
    rw [flip_ordinate_zero]
    exact hp j i
  obtain ⟨C,hCU,hC,hsep⟩ := PacketClosure.small_graph_closure hlin hs
  have hZC : Z ⊆ C := by
    intro z hz
    by_contra hn
    obtain ⟨W,dW,hB,hzW⟩ := hsep z (Finset.mem_sdiff.mpr ⟨hZ hz,hn⟩)
    apply hzW
    change PacketClosure.graph (coords _ _) W = 0
    rw [graph_eq]; apply hc _ hz W dW
    intro t htb
    rw [← graph_eq]; exact hB _ htb
  simpa only [Fintype.card_fin,loss] using (Finset.card_le_card hZC).trans hC

variable [Infinite K]

/-- From a common generic root frame and an angular count on the eligible
neighbors, to the unrestricted target thinning criterion of `EdgeThinning`. -/
theorem root_bound [DecidableEq ι] (U : Finset ι)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) K) (hM : Mᵀ*M=1) (x y : ι → Site d K)
    (R : ι → Finset ι) (D b k : ℕ)
    (he : ∀ z ∈ U, ∀ t ∈ U, t ∈ R z → normSq (y t-y z) = normSq (x t-x z))
    (hcap : AngularCap U M x y (fun z t ↦ t ∈ R z) (2*D+1) b)
    (hr : PointRanks U M x y k D) : EdgeThinning.ClosureBound R U U b (loss d k) :=
  ActualAngularEnergy.closureBound_of_angularCap U M hM x y R (2*D) b (loss d k) he hcap
    (fun B _ Z hZ ↦ small_closure U M x y k D hr B Z hZ)

/-- End-to-end physical segment count from the two concrete generic projection
inputs. The exceptional term allows, in dimension three, all rejected label
pairs to be covered by high-richness match clouds. -/
theorem energy {X γ : Type*} [MetricSpace X] [DecidableEq X]
    (P : Finset X) (S : Finset (X×X)) (hS : S ⊆ P.offDiag)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) K) (hM : Mᵀ*M=1)
    (x y : X×X → Site d K) (R : X×X → Finset (X×X))
    (E : Finset γ) (C : γ → Finset (X×X)) (D b k : ℕ)
    (he : ∀ z ∈ P ×ˢ P, ∀ t ∈ P ×ˢ P, t ∈ R z → normSq (y t-y z) = normSq (x t-x z))
    (hcap : AngularCap (P ×ˢ P) M x y (fun z t ↦ t ∈ R z) (2*D+1) b)
    (hr : PointRanks (P ×ˢ P) M x y k D)
    (hcover : ∀ a ∈ S, ∀ v ∈ S, dist a.1 a.2 = dist v.1 v.2 →
      (a.2,v.2) ∈ R (a.1,v.1) ∨ ∃ e ∈ E, (a.1,v.1) ∈ C e ∧ (a.2,v.2) ∈ C e) :
    S.card ^ 2 ≤ distinctDistances P * (2*P.card^2*(b+1) +
      20*(Nat.log 2 (P.card^2)+1)*loss d k*P.card^2*(b+1) + ∑ e ∈ E, (C e).card^2) :=
  EdgeThinning.good_segment_bound P S hS R E C b (loss d k)
    (root_bound _ M hM x y R D b k he hcap hr) hcover

end Erdos1083.HouseholderEnergy
