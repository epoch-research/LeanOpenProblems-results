import Submission.ConflictWalkAveraging
import Submission.ThetaFamilyEdge

/-!
# Equal-endpoint walk pairs are homomorphic even cycles

This file identifies the paired-walk count used by the conflict selection
criterion with the actual number of graph homomorphisms from `C_{2k}`.
No injectivity is assumed: repeated vertices and edges are allowed in the
count.  The isomorphism between a two-branch theta and the even cycle was
proved previously in `ThetaFamilyEdge`.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictWalkAverage

open E571ThetaFamily E571ConflictFiberAverage

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two walks represented as a two-branch family. -/
def pairPaths (k : ℕ) (ab : EqualEndpointPair (endpoints G k))
    (i : Fin 2) : Fin (k+1) → V :=
  if i = 0 then ab.val.1.val else ab.val.2.val

/-- The two branch maps agree at both endpoints. -/
theorem pairPaths_endpoints (k : ℕ) (ab : EqualEndpointPair (endpoints G k))
    (i j : Fin 2) (u : Fin (k+1)) (hu : u.val = 0 ∨ u.val = k) :
    pairPaths G k ab i u = pairPaths G k ab j u := by
  have he : ab.val.1.val u = ab.val.2.val u := by
    rcases hu with h0 | hk
    · have hidx : u = (⟨0, by omega⟩ : Fin (k+1)) := Fin.ext h0
      rw [hidx]
      exact congrArg Prod.fst ab.property
    · have hidx : u = (⟨k, by omega⟩ : Fin (k+1)) := Fin.ext hk
      rw [hidx]
      exact congrArg Prod.snd ab.property
  fin_cases i <;> fin_cases j <;> simp [pairPaths, he]

/-- Every branch of the pair is a graph homomorphism from the path. -/
theorem pairPaths_adj (k : ℕ) (ab : EqualEndpointPair (endpoints G k))
    (i : Fin 2) (u v : Fin (k+1)) (huv : (pathGraph (k+1)).Adj u v) :
    G.Adj (pairPaths G k ab i u) (pairPaths G k ab i v) := by
  fin_cases i
  · simpa [pairPaths] using ab.val.1.property u v huv
  · simpa [pairPaths] using ab.val.2.property u v huv

/-- A chosen representation of a two-branch theta vertex by a thread and
position.  Consistency at the endpoints is proved below. -/
noncomputable def branchIndex (k : ℕ) (hk : 2 ≤ k) (x : ThetaVertex k 2) : Fin 2 :=
  Classical.choose (theta_vertices_covered k hk 2 (by decide) x)

noncomputable def branchPosition (k : ℕ) (hk : 2 ≤ k) (x : ThetaVertex k 2) : Fin (k+1) :=
  Classical.choose (Classical.choose_spec (theta_vertices_covered k hk 2 (by decide) x))

theorem branch_chosen (k : ℕ) (hk : 2 ≤ k) (x : ThetaVertex k 2) :
    thread k hk 2 (branchIndex k hk x) (branchPosition k hk x) = x :=
  Classical.choose_spec (Classical.choose_spec (theta_vertices_covered k hk 2 (by decide) x))

/-- Glue a pair of walks into a map on the two-branch theta vertices. -/
noncomputable def gluedPair (k : ℕ) (hk : 2 ≤ k)
    (ab : EqualEndpointPair (endpoints G k)) (x : ThetaVertex k 2) : V :=
  pairPaths G k ab (branchIndex k hk x) (branchPosition k hk x)

/-- The glued map restricts to each of the original walks. -/
theorem gluedPair_thread (k : ℕ) (hk : 2 ≤ k)
    (ab : EqualEndpointPair (endpoints G k)) (i : Fin 2) (u : Fin (k+1)) :
    gluedPair G k hk ab (thread k hk 2 i u) = pairPaths G k ab i u := by
  dsimp only [gluedPair]
  have h := (thread_eq_iff k hk 2 _ _ _ _).mp (branch_chosen k hk (thread k hk 2 i u))
  obtain ⟨hpos, hcase⟩ := h
  rw [hpos]
  rcases hcase with hend | hi
  · exact pairPaths_endpoints G k ab _ _ _ (by simpa only [hpos] using hend)
  · rw [hi]

/-- A paired walk is a homomorphism from the two-branch theta. -/
noncomputable def thetaHomOfPair (k : ℕ) (hk : 2 ≤ k)
    (ab : EqualEndpointPair (endpoints G k)) : (theta k hk 2) →g G :=
  ⟨gluedPair G k hk ab, by
    intro x y hxy
    obtain ⟨i, u, v, huv, rfl, rfl⟩ := (theta_adj_iff k hk 2 x y).mp hxy
    rw [gluedPair_thread, gluedPair_thread]
    exact pairPaths_adj G k ab i u v huv⟩

@[simp] theorem thetaHomOfPair_thread (k : ℕ) (hk : 2 ≤ k)
    (ab : EqualEndpointPair (endpoints G k)) (i : Fin 2) (u : Fin (k+1)) :
    thetaHomOfPair G k hk ab (thread k hk 2 i u) = pairPaths G k ab i u :=
  gluedPair_thread G k hk ab i u

/-- Restrict a theta homomorphism to its two threads. -/
noncomputable def pairOfThetaHom (k : ℕ) (hk : 2 ≤ k) (h : (theta k hk 2) →g G) :
    EqualEndpointPair (endpoints G k) := by
  let A : KWalk G k := ⟨fun u => h (thread k hk 2 0 u), by
    intro u v huv
    apply h.map_adj
    exact (theta_adj_iff k hk 2 _ _).mpr ⟨0,u,v,huv,rfl,rfl⟩⟩
  let B : KWalk G k := ⟨fun u => h (thread k hk 2 1 u), by
    intro u v huv
    apply h.map_adj
    exact (theta_adj_iff k hk 2 _ _).mpr ⟨1,u,v,huv,rfl,rfl⟩⟩
  refine ⟨(A,B), ?_⟩
  apply Prod.ext
  · exact congrArg h (thread_first_eq k hk 2 0 1)
  · exact congrArg h (thread_last_eq k hk 2 0 1)

@[simp] theorem pairOfThetaHom_first (k : ℕ) (hk : 2 ≤ k)
    (h : (theta k hk 2) →g G) (u : Fin (k+1)) :
    (pairOfThetaHom G k hk h).val.1.val u = h (thread k hk 2 0 u) := rfl

@[simp] theorem pairOfThetaHom_second (k : ℕ) (hk : 2 ≤ k)
    (h : (theta k hk 2) →g G) (u : Fin (k+1)) :
    (pairOfThetaHom G k hk h).val.2.val u = h (thread k hk 2 1 u) := rfl

/-- Equal-endpoint walk pairs and two-branch theta homomorphisms are
bijective, including all non-injective homomorphisms. -/
noncomputable def pairedWalksEquivThetaHom (k : ℕ) (hk : 2 ≤ k) :
    EqualEndpointPair (endpoints G k) ≃ ((theta k hk 2) →g G) where
  toFun := thetaHomOfPair G k hk
  invFun := pairOfThetaHom G k hk
  left_inv := by
    intro ab
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext u
      simp [pairPaths]
    · apply Subtype.ext
      funext u
      simp [pairPaths]
  right_inv := by
    intro h
    apply RelHom.ext
    intro x
    obtain ⟨i,u,rfl⟩ := theta_vertices_covered k hk 2 (by decide) x
    rw [thetaHomOfPair_thread]
    fin_cases i <;> simp [pairPaths]

/-- Homomorphisms out of the two isomorphic pattern graphs are bijective. -/
noncomputable def thetaHomEquivCycleHom (k : ℕ) (hk : 2 ≤ k) :
    ((theta k hk 2) →g G) ≃ ((cycleGraph (2*k)) →g G) where
  toFun h := h.comp (cycleIsoThetaTwo k hk).toHom
  invFun h := h.comp (cycleIsoThetaTwo k hk).symm.toHom
  left_inv := by
    intro h
    apply RelHom.ext
    intro x
    simp
  right_inv := by
    intro h
    apply RelHom.ext
    intro x
    simp

/-- The total paired-walk count is precisely the homomorphic `2k`-cycle
count, not merely an upper or lower bound for it. -/
theorem totalPairedWalks_eq_cycleHom_card (k : ℕ) (hk : 2 ≤ k) :
    totalPairedWalks G k = Fintype.card ((cycleGraph (2*k)) →g G) := by
  classical
  letI : Fintype ((theta k hk 2) →g G) := Fintype.ofFinite _
  calc
    totalPairedWalks G k = Fintype.card (EqualEndpointPair (endpoints G k)) := by
      convert! totalPairedWalks_eq_card G k
    _ = Fintype.card ((theta k hk 2) →g G) :=
      Fintype.card_congr (pairedWalksEquivThetaHom G k hk)
    _ = Fintype.card ((cycleGraph (2*k)) →g G) :=
      Fintype.card_congr (thetaHomEquivCycleHom G k hk)

end E571ConflictWalkAverage
