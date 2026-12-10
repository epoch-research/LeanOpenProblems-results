import Submission.Proof.StratClosure
import Submission.Proof.TangentMinor

/-! .                                                                   

                                                                                                
                                                                                        
                                                                                                   
                                                                                                    
                                                                                                   
                       
-/

namespace Erdos1083.Strat
open Finset MvPolynomial Matrix
open scoped Classical
noncomputable section

variable (σ B : Type*) [CommRing B]

structure Block where
  k : ℕ
  eqn : Fin k → MvPolynomial σ B
  col : Fin k → σ

namespace Block
variable {σ B}

/-- .                                                                     
                                                                                      -/
def jac (b : Block σ B) : Matrix (Fin b.k) (Fin b.k) (MvPolynomial σ B) :=
  .of fun r j => pderiv (b.col j) (b.eqn r)

def minor (b : Block σ B) := b.jac.det

/-- .                                                                                      -/
def snocEquiv (k : ℕ) : Fin k ⊕ Unit ≃ Fin (k+1) := Fintype.equivOfCardEq (by simp)

def append (b : Block σ B) (i : σ) (p : MvPolynomial σ B) : Block σ B where
  k := b.k+1
  eqn := (Sum.elim b.eqn (fun _ => p)) ∘ (snocEquiv b.k).symm
  col := (Sum.elim b.col (fun _ => i)) ∘ (snocEquiv b.k).symm

/-- .                                                                  -/
def V (b : Block σ B) (i : σ) (p : MvPolynomial σ B) := (b.append i p).minor

/-- .                                                                     -/
theorem V_apply (b : Block σ B) (i : σ) (p : MvPolynomial σ B) :
    b.V i p = b.minor * pderiv i p -
       (fun j => pderiv (b.col j) p) ⬝ᵥ (b.jac.adjugate *ᵥ fun j => pderiv i (b.eqn j)) := by
  let M := fromBlocks b.jac (replicateCol Unit (fun j => pderiv i (b.eqn j)))
    (replicateRow Unit (fun j => pderiv (b.col j) p)) (of fun _ _ => pderiv i p)
  have hj : (b.append i p).jac = reindex (snocEquiv _) (snocEquiv _) M := by
    apply Matrix.ext
    intro r j
    change pderiv ((Sum.elim b.col fun _ => i) ((snocEquiv _).symm j))
        ((Sum.elim b.eqn fun _ => p) ((snocEquiv _).symm r)) =
      M ((snocEquiv _).symm r) ((snocEquiv _).symm j)
    cases (snocEquiv b.k).symm r <;> cases (snocEquiv b.k).symm j <;> rfl
  unfold V minor
  exact (congrArg (fun A : Matrix (Fin (b.k+1)) (Fin (b.k+1)) _ => A.det) hj).trans <|
    (det_reindex_self (snocEquiv _) M).trans (TangentMinor.det_bordered ..)

variable {K : Type*} [CommRing K]

/-- .                                                                                       -/
def ValidAt (Φ : MvPolynomial σ B →+* K) (b : Block σ B) : Prop :=
  (∀ j, Φ (b.eqn j) = 0) ∧ Φ b.minor ≠ 0

theorem ValidAt.append {b : Block σ B} {Φ : MvPolynomial σ B →+* K}
    (h : b.ValidAt Φ) {i : σ} {p : MvPolynomial σ B} (hp : Φ p = 0)
    (hi : Φ (b.V i p) ≠ 0) : (b.append i p).ValidAt Φ := by
  refine ⟨fun j => ?_,hi⟩
  obtain ⟨u,rfl⟩ := (snocEquiv b.k).surjective j
  rcases u with j | _ <;> simp [Block.append,h.1,hp]

theorem ValidAt.injective {b : Block σ B} {Φ : MvPolynomial σ B →+* K}
    (h : b.ValidAt Φ) : Function.Injective b.col := by
  intro i j hij
  by_contra hne
  have h0 : b.minor = 0 := Matrix.det_zero_of_column_eq hne (M := b.jac) (by simp [jac,hij])
  exact h.2 (by rw [h0, map_zero])

theorem ValidAt.size_le [Fintype σ] {b : Block σ B} {Φ : MvPolynomial σ B →+* K}
    (h : b.ValidAt Φ) : b.k ≤ Fintype.card σ := by
  simpa using Fintype.card_le_of_injective b.col h.injective

variable [Fintype σ] [IsNoetherianRing B]

/-- .                                                                        -/
def cert (H : Finset (MvPolynomial σ B)) (b : Block σ B) : Cert b.V H :=
  (cert_nonempty b.V H).some

def SettledAt (H : Finset (MvPolynomial σ B)) (Φ : MvPolynomial σ B →+* K) (b : Block σ B) :=
  b.ValidAt Φ ∧ ∀ j, Φ ((b.cert H).Z j) = 0

def children (H : Finset (MvPolynomial σ B)) (b : Block σ B) : Finset (Block σ B) :=
  univ.image (fun pi : σ × Fin (b.cert H).m => b.append pi.1 ((b.cert H).Z pi.2))

/-- .                                                               -/
def tree (H : Finset (MvPolynomial σ B)) (b : Block σ B) : ℕ → Finset (Block σ B)
  | 0 => {b}
  | t+1 => insert b ((b.children H).biUnion fun c => tree H c t)

protected lemma mem_tree (H : Finset (MvPolynomial σ B)) (b : Block σ B) (t : ℕ) : b ∈ b.tree H t := by
  cases t <;> simp [tree]

lemma settled_or_child (H : Finset (MvPolynomial σ B)) (b : Block σ B)
    (Φ : MvPolynomial σ B →+* K) (hH : ∀ h ∈ H, Φ h = 0) (hb : b.ValidAt Φ) :
    b.SettledAt H Φ ∨ ∃ c ∈ b.children H, c.k = b.k+1 ∧ c.ValidAt Φ := by
  rcases (b.cert H).locate (Φ · = 0) hH with h | ⟨j,i,hq,hi⟩
  · exact Or.inl ⟨hb,h⟩
  · refine Or.inr ⟨b.append i ((b.cert H).Z j), ?_,rfl,hb.append hq hi⟩
    exact mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩

theorem exists_settled (H : Finset (MvPolynomial σ B)) (Φ : MvPolynomial σ B →+* K)
    (hH : ∀ h ∈ H, Φ h = 0) (b : Block σ B) (hb : b.ValidAt Φ) (t : ℕ)
    (ht : Fintype.card σ ≤ b.k+t) : ∃ c ∈ b.tree H t, c.SettledAt H Φ := by
  induction t generalizing b with
  | zero =>
    rcases settled_or_child H b Φ hH hb with h | ⟨_,_,hk,hv⟩
    · exact ⟨b,b.mem_tree ..,h⟩
    · have := hv.size_le
      omega
  | succ t ih =>
    rcases settled_or_child H b Φ hH hb with h | ⟨c,hc,hk,hv⟩
    · exact ⟨b,b.mem_tree ..,h⟩
    · obtain ⟨z,hz,hz'⟩ := ih c hv (by omega)
      exact ⟨z,mem_insert_of_mem (mem_biUnion.mpr ⟨c,hc,hz⟩),hz'⟩

variable (σ B) in
/-- .                              -/
def start : Block σ B := ⟨0,Fin.elim0,Fin.elim0⟩

/-- .                                                                                  
                                                                                                   
                                                                            -/
theorem uniform_regular_cover (H : Finset (MvPolynomial σ B)) :
    ∃ L : Finset (Block σ B), ∀ (Φ : MvPolynomial σ B →+* K), [Nontrivial K] →
      (∀ h ∈ H, Φ h = 0) → ∃ c ∈ L, c.SettledAt H Φ := by
  use (start σ B).tree H (Fintype.card σ)
  intro Φ nt hH
  apply exists_settled H Φ hH
  · refine ⟨fun j => Fin.elim0 j,?_⟩
    have hm : (start σ B).minor = 1 := Matrix.det_isEmpty (n := Fin 0)
    rw [hm,map_one]
    exact one_ne_zero
  · simp [start]

end Block
end
end Erdos1083.Strat
