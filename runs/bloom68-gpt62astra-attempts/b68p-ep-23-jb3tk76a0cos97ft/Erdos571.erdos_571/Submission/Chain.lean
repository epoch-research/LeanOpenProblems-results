import Submission.ChainArithmetic
import Submission.ChainBase
import Submission.ChainParity
import Submission.ChainStitch
import Submission.ChainHalf
import Submission.Densify

/-!
# Guarded-chain interface for the sparse half

`SparseInduction` collects the two oriented forcing statements proved in
`Submission.GuardedUpper`. The proof uses `Word.single_forces`, `Word.satellite_smaller`, and
`Word.Limb.smaller` for induction on edges before powering. `Word.Occurs`
uses the absolute orientation bit; `baseAt` converts the side of any given
core to that bit. In particular no odd-length restriction silently changes
sides. Both candidates in the even statement have the same long length.

For the graphs witnessing the sparse arithmetic, `sparseHalf_of_forcing`
connects the ordinary unlabelled power upper to the exact-count densification
interface. At equality `B=2P` there is no chain-forcing hypothesis at all.
-/
namespace E571.Chain
open SimpleGraph Finset Erdos571Clean

/-- Odd and opposite-side even assertions used by the satellite induction.
No uniformity over words, powers, or orientations is required. -/
structure SparseInduction : Prop where
  odd : ∀ {P B : ℕ} (W : Word), W.Eligible P B → Odd W.k → ∀ (b : Bool) (t : ℕ), 0 < t →
    Forces P B (fun H => W.Occurs H b t)
  even : ∀ {P B : ℕ} (W F : Word), W.k = F.k → Even W.k → W.Eligible P B → F.Eligible P B →
    ∀ t q : ℕ, 0 < t → 0 < q → Forces P B (fun H => W.Occurs H false t ∨ F.Occurs H true q)

/-- The diagonal unlabelled consequence; the induction itself must not
replace both even candidates simultaneously in a smaller-host application. -/
def ChainForcing : Prop := ∀ {P B : ℕ} (W : Word), W.Eligible P B → ∀ t : ℕ, 0 < t →
    Forces P B (fun H => W.power t ⊑ H.G)

theorem SparseInduction.forcing (h : SparseInduction) : ChainForcing := by
  intro P B W elig t ht K
  rcases Nat.even_or_odd W.k with he|ho
  · obtain ⟨C,hh⟩ := h.even W W rfl he elig elig t t ht ht K
    refine ⟨C,fun n d H hn hr hd => ?_⟩
    rcases hh n d H hn hr hd with ⟨f,_⟩|⟨f,_⟩ <;> exact ⟨f⟩
  · obtain ⟨C,hh⟩ := h.odd W elig ho false t ht K
    exact ⟨C,fun n d H hn hr hd => ⟨(hh n d H hn hr hd).choose⟩⟩

theorem counted_template {P B : ℕ} (W : Word) (hp : W.longCount = P) (hb : W.measure = B) :
    Densify.Eligible (B-P) B W.graph W.roots := by
  refine ⟨W.connected,W.bipartite,W.independent,W.roots_nonempty,W.roots_proper,?_,W.edge_count.trans hb⟩
  rw [W.free_count,hp,hb]

theorem sparseHalf_of_forcing (upper : ChainForcing) : Densify.SparseHalf.{0} := by
  intro a b ha hab half
  by_cases he : b = 2*a
  · subst b; apply (Half.eligible ha).realizable
    apply Densify.powerUpper_of_forces Densify.regularizeBridge ha hab
    refine ⟨0,fun t _ => ?_⟩; simpa only [two_mul,Nat.add_sub_cancel] using Half.forces ha t
  · obtain ⟨W,_,el,hl,hb⟩ := Arithmetic.sparse_word (b-a) b (by omega) (by omega)
    have hFree : b-(b-a) = a := by omega
    apply (hFree ▸ counted_template W hl hb).realizable
    exact Densify.powerUpper_of_forces Densify.regularizeBridge ha hab ⟨1,fun t ht => upper W el t ht⟩

theorem sparseHalf_of_induction (h : SparseInduction) : Densify.SparseHalf.{0} := sparseHalf_of_forcing h.forcing

end E571.Chain
