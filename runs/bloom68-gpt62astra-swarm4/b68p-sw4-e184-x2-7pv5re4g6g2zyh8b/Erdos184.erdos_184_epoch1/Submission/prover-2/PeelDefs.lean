import Submission.CoarseCaps
import Submission.Conversion

/-! # Finite interfaces for local peeling with routed path closures -/
namespace Erdos184Aux

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Disjoint nonempty paths covering all intra-`A` edges except a listed edge set. -/
structure InteriorPaths (G : SimpleGraph V) (A : Finset V) (bad : Finset (Sym2 V)) where
  k : ℕ
  card_le : k ≤ 2 * A.card
  src : Fin k → V
  dst : Fin k → V
  path : ∀ i, G.Walk (src i) (dst i)
  ne : ∀ i, src i ≠ dst i
  simple : ∀ i, (path i).IsPath
  supp : ∀ i, ∀ x ∈ (path i).support, x ∈ A
  disjoint : Pairwise (fun i j ↦ Disjoint (path i).edgeSet (path j).edgeSet)
  avoid : ∀ i, Disjoint (path i).edgeSet (↑bad : Set (Sym2 V))
  covers : ∀ e ∈ G.edgeSet, e ∈ A.sym2 → e ∉ bad → ∃ i, e ∈ (path i).edgeSet
  load : ∀ x : V, (Finset.univ.filter (fun i ↦ src i = x)).card +
    (Finset.univ.filter (fun i ↦ dst i = x)).card ≤ 5

/-- Simple sequences of cluster visits with assigned physical jump edges. A slot is
one cluster on a chain beginning at `entry` and ending at `exitV`. -/
structure CopyChains {G : SimpleGraph V} {A : Finset V} {bad : Finset (Sym2 V)}
    (P : InteriorPaths G A bad) {t : ℕ} (C : Fin t → Finset V)
    (F : Fin t → Fin t → Finset (Sym2 V)) where
  n : Fin P.k → ℕ
  cluster : ∀ i, Fin (n i+1) → Fin t
  entry : ∀ i, Fin (n i+1) → V
  exitV : ∀ i, Fin (n i+1) → V
  first : ∀ i, entry i 0 = P.src i
  last : ∀ i, exitV i (Fin.last (n i)) = P.dst i
  inPart : ∀ i j, entry i j ∈ C (cluster i j) ∧ exitV i j ∈ C (cluster i j)
  cluster_inj : ∀ i, Function.Injective (cluster i)
  copy_mem : ∀ i (j : Fin (n i)), s(exitV i j.castSucc, entry i j.succ) ∈
    F (cluster i j.castSucc) (cluster i j.succ) ∩ (Aᶜ).sym2
  copy_adj : ∀ i (j : Fin (n i)), G.Adj (exitV i j.castSucc) (entry i j.succ)
  copy_inj : Function.Injective (fun p : Σ i, Fin (n i) ↦
    s(exitV p.1 p.2.castSucc,entry p.1 p.2.succ))

/-- A layer of already routed paths with pairwise edge-disjoint, simple, `A`-avoiding links. -/
structure Routed {G : SimpleGraph V} {A : Finset V} {bad : Finset (Sym2 V)}
    {P : InteriorPaths G A bad} {t : ℕ} {C : Fin t → Finset V}
    {F : Fin t → Fin t → Finset (Sym2 V)} (B : CopyChains P C F) where
  link : ∀ i j, G.Walk (B.entry i j) (B.exitV i j)
  simple : ∀ i j, (link i j).IsPath
  supp : ∀ i j, ∀ z ∈ (link i j).support, z ∈ C (B.cluster i j)
  outside : ∀ i j, ∀ z ∈ (link i j).support, z = B.entry i j ∨ z = B.exitV i j ∨ z ∉ A
  indirect : ∀ i j, s(B.entry i j,B.exitV i j) ∉ (link i j).edgeSet
  disjoint : Pairwise (fun x y : Σ i, Fin (B.n i+1) ↦
    Disjoint (link x.1 x.2).edgeSet (link y.1 y.2).edgeSet)

/-- The result of choosing a large vertex sample and suitable reservoirs. -/
structure Ready (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V) (q : ℕ) where
  t : ℕ
  t_le : t ≤ q^4
  C : Fin t → Finset V
  part_sub : ∀ i, C i ⊆ U
  part_disj : Pairwise (fun i j ↦ Disjoint (C i) (C j))
  F : Fin t → Fin t → Finset (Sym2 V)
  badV : Finset V
  deck : Finset (Finset V)
  caps : CoarseCaps G q U.card C F badV deck
  A : Finset V
  subset_S : A ⊆ S
  part_cover : ∀ v ∈ A, ∃ i, v ∈ C i
  many : U.card ≤ 100000000 * A.card
  avoid : Disjoint A badV
  thin : ThinOn q A deck
  router : ∀ i, Links G q A (C i)

end Erdos184Aux
