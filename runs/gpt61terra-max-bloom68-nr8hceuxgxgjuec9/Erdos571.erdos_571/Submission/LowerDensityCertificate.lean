import Submission.LowerDensityPadding
import Submission.RootedEmbedding

/-!
# Combining density, obstruction certificates, and padding

This optional integration uses the existing non-effective integral rooted
family certificate. It excludes *labelled* rooted powers (even overlapping
copies) and keeps the dense host after padding. It assumes no upper bound for
any extremal number.
-/

open Finset MvPolynomial
open scoped BigOperators Classical
open E571LowerTrdeg E571LowerCertificate E571Rooted

namespace E571LowerDensity

set_option maxHeartbeats 400000

/-- A certificate forbidding `P` injective rooted embeddings forbids the
existing labelled rooted-power predicate with `P+1` copies. The extra copy
makes the conclusion meaningful even if the chosen `P` happens to be zero. -/
theorem no_rootedPower_of_embedding_certificate
    {W K : Type*} [Fintype W] [DecidableEq W] [Field K]
    (T : SimpleGraph W) (U : Finset W) (b d P : ℕ)
    [Fintype (Tagged b K)] [DecidableEq (Tagged b K)]
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → K)
    (hcert : ∀ (root : W → Tagged b K) (f : Fin P → (W ↪ Tagged b K)),
      Function.Injective f → (∀ i, f i ∈ rootedCopySet T U b d c root) → False) :
    ¬ HasRootedPower T (genericHost b d c) U (P+1) := by
  classical
  rintro ⟨root, fs, hfs, hmem⟩
  let f : Fin P → (W ↪ Tagged b K) := fun i =>
    ⟨fs i.castSucc, ((mem_rootedCopies T (genericHost b d c) U root _).mp (hmem i.castSucc)).1⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    apply Fin.castSucc_injective
    apply hfs
    exact congrArg (fun e : W ↪ Tagged b K => (e : W → Tagged b K)) hij
  have hcopy (i : Fin P) : f i ∈ rootedCopySet T U b d c root := by
    have h := (mem_rootedCopies T (genericHost b d c) U root _).mp (hmem i.castSucc)
    exact ⟨h.2.2, h.2.1⟩
  exact hcert root f hfinj hcopy

/-- Adding isolated vertices preserves labelled rooted-power avoidance if the
pattern has no isolated vertex. No assumption of disjoint copies is used. -/
theorem no_rootedPower_map_of_no_isolated
    {W V X : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    [Fintype X] [DecidableEq X]
    (T : SimpleGraph W) (G : SimpleGraph V) (U : Finset W) (P : ℕ)
    (hP : 0 < P) (hno : ∀ w : W, ∃ w', T.Adj w w')
    (hfree : ¬ HasRootedPower T G U P) (ι : V ↪ X) :
    ¬ HasRootedPower T (G.map ι) U P := by
  classical
  rintro ⟨root, fs, hfs, hmem⟩
  have hprops (i : Fin P) := (mem_rootedCopies T (G.map ι) U root (fs i)).mp (hmem i)
  have hrange : ∀ (i : Fin P) (w : W), ∃ v : V, ι v = fs i w := by
    intro i w
    obtain ⟨w', hw⟩ := hno w
    have hadj := (hprops i).2.1 w w' hw
    obtain ⟨v, v', hvv', hv, hv'⟩ := (SimpleGraph.map_adj ι G _ _).mp hadj
    exact ⟨v, hv⟩
  choose f hf using hrange
  let i₀ : Fin P := ⟨0, hP⟩
  let root' : W → V := f i₀
  have hfinj : Function.Injective f := by
    intro i j hij
    apply hfs
    funext w
    rw [← hf i w, ← hf j w, congrFun hij w]
  have hcopies : ∀ i, f i ∈ rootedCopies T G U root' := by
    intro i
    apply (mem_rootedCopies T G U root' (f i)).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      apply (hprops i).1
      rw [← hf i a, ← hf i b, hab]
    · intro a b hab
      apply (SimpleGraph.map_adj_apply (G := G) (f := ι)).mp
      rw [hf i a, hf i b]
      exact (hprops i).2.1 a b hab
    · intro w hw
      apply ι.injective
      change ι (f i w) = ι (f i₀ w)
      rw [hf i w, hf i₀ w, (hprops i).2.2 w hw, (hprops i₀).2.2 w hw]
  exact hfree ⟨root', f, hfinj, hcopies⟩


/-- The existing non-effective rooted-family certificate and the new density
argument hold simultaneously over *every* sufficiently large good finite
field. The certificate even excludes the family after arbitrary field
extensions; no independence between that event and the edge count is used. -/
theorem balanced_dense_generic_host_and_rooted_certificate
    {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (U : Finset W) (b d : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hdpos : 1 ≤ d)
    (hdegree : (b * (rootIndices U).card + 1) * b ≤ d + 1)
    (hsize : U.card < 2*b) :
    ∃ (P : ℕ) (Δ : MvPolynomial (CoeffIndex U b d) ℤ) (bad : Finset ℕ),
      Δ ≠ 0 ∧ 0 ∉ bad ∧
      ∀ (K : Type*) [Field K] [Fintype K], ringChar K ∉ bad →
        Δ.totalDegree + 4 < Fintype.card K →
        ∃ c : CoeffIndex U b d → K,
          MvPolynomial.aeval c Δ ≠ 0 ∧ (genericHost b d c).IsBipartite ∧
          Fintype.card (Tagged b K) = 2 * (Fintype.card K)^b ∧
          (Fintype.card K) ^ (2*b - U.card) ≤ 2 * #((genericHost b d c).edgeFinset) ∧
          ∀ (L : Type*) [Field L] [Algebra K L]
            (root : W → Tagged b L) (f : Fin P → (W ↪ Tagged b L)),
            Function.Injective f →
              (∀ i, f i ∈ rootedCopySet T U b d ((algebraMap K L) ∘ c) root) → False := by
  obtain ⟨P, Δ, bad, hΔ, hzero, hred, _, hforbid⟩ :=
    generic_host_integral_obstruction T U hbalanced b d hb hdegree
  refine ⟨P, Δ, bad, hΔ, hzero, ?_⟩
  intro K _ _ hgood hq
  have hsize' : Fintype.card (↥U) < 2*b := by simpa using hsize
  obtain ⟨c, hc, hbip, hv, hedges⟩ :=
    exists_dense_genericHost_avoiding_obstruction b d hdpos hsize' Δ (hred K hgood) hq
  refine ⟨c, hc, hbip, hv, ?_, hforbid K c hc⟩
  simpa only [Fintype.card_coe] using hedges

/-- A non-effective fixed rooted-copy obstruction and the density argument
produce, for every sufficiently large `n`, an `n`-vertex bipartite graph with
no `P+1` distinct labelled rooted copies and the desired exponent.  The
pattern need only satisfy balance, the displayed size/degree conditions, and
have no isolated vertices; it need not be a tree. -/
theorem balanced_dense_no_rootedPower_all_n
    {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (U : Finset W) (b d : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hbpos : 0 < b) (hdpos : 1 ≤ d)
    (hdegree : (b * (rootIndices U).card + 1) * b ≤ d + 1)
    (hsize : U.card < 2*b) (hno : ∀ w : W, ∃ w', T.Adj w w') :
    ∃ P N : ℕ, ∀ n ≥ N, ∃ H : SimpleGraph (Fin n),
      H.IsBipartite ∧ ¬ HasRootedPower T H U (P+1) ∧
      n^(2*b - U.card) ≤
        (2^b * (2^(b+1))^(2*b - U.card)) * (#H.edgeFinset)^b := by
  classical
  obtain ⟨P, Δ, hΔ, _, hforbid⟩ :=
    generic_host_integer_certificate T U hbalanced b d hb hdegree
  have hs : Fintype.card (↥U) < 2*b := by simpa using hsize
  obtain ⟨N, hN⟩ := exists_padded_dense_nonvanishing_host b d hbpos hdpos hs Δ hΔ
  refine ⟨P, N, ?_⟩
  intro n hn
  obtain ⟨p, hp, c, ι, hc, hbip, hedges⟩ := hN n hn
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fintype (Tagged b (ZMod p)) := Fintype.ofFinite _
  letI : DecidableEq (Tagged b (ZMod p)) := Classical.decEq _
  have hcert : ∀ (root : W → Tagged b (ZMod p))
      (f : Fin P → (W ↪ Tagged b (ZMod p))),
      Function.Injective f → (∀ i, f i ∈ rootedCopySet T U b d c root) → False :=
    hforbid (ZMod p) c hc
  have hfree : ¬ HasRootedPower T (genericHost b d c) U (P+1) :=
    no_rootedPower_of_embedding_certificate T U b d P c hcert
  have hfree' : ¬ HasRootedPower T ((genericHost b d c).map ι) U (P+1) :=
    no_rootedPower_map_of_no_isolated T _ U _ (by omega) hno hfree ι
  refine ⟨(genericHost b d c).map ι, hbip, hfree', ?_⟩
  simp only [Fintype.card_coe] at hedges
  convert hedges using 1
  congr 3
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

#print axioms no_rootedPower_of_embedding_certificate
#print axioms no_rootedPower_map_of_no_isolated
#print axioms balanced_dense_generic_host_and_rooted_certificate
#print axioms balanced_dense_no_rootedPower_all_n

end E571LowerDensity
