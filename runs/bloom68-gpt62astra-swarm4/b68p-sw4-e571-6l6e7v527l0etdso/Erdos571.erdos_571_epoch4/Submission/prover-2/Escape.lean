import Submission.Generic

/-!
# Finite specializations avoiding rooted graph powers

If the polynomial graph could never avoid high powers, an ultrapower would contain
uncountably many compatible tuples. Select independent coordinates and interpolate
to contradict the bound on the number of generators.
-/

namespace Erdos571.Generic
noncomputable section
open Filter Set Function Cardinal
open scoped BigOperators

abbrev Pre (n : ℕ) := Set (Fin n)

def pref (S : Set ℕ) (n : ℕ) : Pre n := Fin.val ⁻¹' S

private instance : Uncountable (Set ℕ) := uncountable_iff_forall_not_surjective.mpr cantor_surjective

abbrev ulim := (hyperfilter ℕ).toFilter
abbrev Lim (K : Type) := Germ ulim K

lemma pref_separates {S T : Set ℕ} (h : ∀ᶠ n in ulim, pref S n = pref T n) : S = T := by
  ext j
  have hh := h.and ((eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop)
  obtain ⟨n,h,hjn⟩ := hh.exists
  exact Set.ext_iff.mp h ⟨j,hjn⟩

section Fields

variable {F : ℕ → Type} [∀ n, Field (F n)] {K : Type} [Field K]

def lim (emb : ∀ n, F n →+* K) : (∀ n, F n) →+* Lim K :=
  (Germ.coeRingHom ulim).comp (RingHom.pi fun n => (emb n).comp (Pi.evalRingHom F n))

lemma lim_eq (emb : ∀ n, F n →+* K) {f g : ∀ n, F n} : lim emb f = lim emb g ↔ ∀ᶠ n in ulim, f n = g n := by
  change Germ.ofFun _ = Germ.ofFun _ ↔ _
  rw [Germ.coe_eq]
  exact eventually_congr (Eventually.of_forall fun n => (emb n).injective.eq_iff)

lemma lim_injective {P J : Type} {Q : ℕ → Type} [Finite J] (emb : ∀ n, F n →+* K)
    (pick : P → ∀ n, Q n) (hp : ∀ i j, (∀ᶠ n in ulim, pick i n = pick j n) → i = j)
    (x : ∀ n, Q n → J → F n) (hx : ∀ n, Injective (x n)) :
    Injective (fun t : P => fun j : J => lim emb (fun n => x n (pick t n) j)) := by
  intro i i' hh
  apply hp i i'
  have h := eventually_all.mpr (fun j : J => (lim_eq emb).mp (congrFun hh j))
  exact h.mono (fun n hn => hx n (funext hn))

lemma lim_mem_range {J : Type} [Finite J] (emb : ∀ n, F n →+* K) (f : ∀ n, J → F n) (g : ∀ n, F n)
    (h : ∀ n, g n ∈ range (f n)) : lim emb g ∈ range (fun j => lim emb (fun n => f n j)) := by
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall h : ∀ᶠ n in ulim, ∃ j, f n j = g n)
  exact ⟨j,(lim_eq emb).2 hj⟩

lemma lim_exists_independent {k I : Type} [Field k] [Algebra k (Lim K)] [Countable k] [Fintype I]
    (emb : ∀ n, F n →+* K) (large : ∀ n, Pre n ↪ F n) :
    ∃ c : ∀ n, I → F n, AlgebraicIndependent k (fun i => lim emb (fun n => c n i)) := by
  let x (S : Set ℕ) (_ : Unit) := lim emb fun n => large n (pref S n)
  have hx : Injective x := by
    intro S T h
    exact pref_separates (((lim_eq emb).1 (congrFun h ())).mono fun n hn => (large n).injective hn)
  obtain ⟨pick, j, _, hi⟩ := select_markers (k := k) ((↑) : (∅ : Set (Lim K)) → Lim K)
    ((algebraicIndependent_empty_iff ..).mpr (algebraMap k _).injective) x hx (Fintype.card I)
  refine ⟨fun n i => large n (pref (pick (Fintype.equivFin I i)) n), ?_⟩
  exact hi.comp (fun i => Sum.inr (Fintype.equivFin I i)) (Sum.inr_injective.comp (Fintype.equivFin I).injective)

lemma proj_map {S A : Type*} [CommSemiring S] [CommSemiring A] (φ : S →+* A)
    {d} (u : Fin d → S) (x : S) : φ (proj u x) = proj (φ ∘ u) (φ x) := by simp [proj]

lemma out_map {S A : Type*} [CommSemiring S] [CommSemiring A] (φ : S →+* A)
    {a m L d} (c : Par a m L → S) (u : Fin d → S) (i : Fin a) : φ (out c u i) = out (φ ∘ c) (φ ∘ u) i := by
  simp [out, proj_map, Function.comp_def]

lemma lim_out {a m L d} (emb : ∀ n, F n →+* K) (c : ∀ n, Par a m L → F n) (u : ∀ n, Fin d → F n) (i : Fin a) :
    lim emb (fun n => out (c n) (u n) i) = out (fun j => lim emb (fun n => c n j)) (fun l => lim emb (fun n => u n l)) i := by
  let cf := fun j n => c n j
  let uf := fun j n => u n j
  convert out_map (lim emb) cf uf i using 2
  funext n
  exact (out_map (Pi.evalRingHom F n) cf uf i).symm
  all_goals rfl

end Fields

/-- A fixed tuple of `r*b` root coordinates, and `p` pairwise distinct tuples of `a*b` additional
coordinates. Each additional tuple must supply `b` separate input/output evaluations, all from
the coordinates of the tuple and the shared roots. -/
def Patches {K P : Type} {a d : ℕ} (b r : ℕ) (f : (Fin d → K) → Fin a → K) :=
  ∃ (w : Fin r × Fin b → K) (x : P → Fin a × Fin b → K) (u : P × Fin b → Fin d → K),
    Injective x ∧ Injective u ∧
    (∀ z j, u z j ∈ range (Sum.elim w (x z.1))) ∧
    (∀ z i, f (u z) i ∈ range (Sum.elim w (x z.1)))

lemma not_uncountable_patches {k K P : Type} [Field k] [Field K] [Algebra k K] [Countable k] [Uncountable P]
    {a d b r m L : ℕ} (hm : m = (r*b+1)*b) (hL : (m*m)*d < L)
    (c : Par a m L → K) (hc : AlgebraicIndependent k c) : ¬ Patches (P := P) b r (out (d := d) c) := by
  classical
  rintro ⟨w,x,u,hx,hu,h1,h2⟩
  let s := r*b+1
  obtain ⟨pick,j,hp,hj⟩ := select_markers c hc x hx s
  let e : Fin m ≃ Fin s × Fin b := (Fintype.equivFinOfCardEq (by simpa [s] using hm.symm)).symm
  let pfun (z : Fin m) : P × Fin b := (pick (e z).1, (e z).2)
  let g := Sum.elim w (fun z : Fin s × (Fin a × Fin b) => x (pick z.1) z.2)
  have hp' : Injective pfun := (hp.prodMap Function.injective_id).comp e.injective
  have hsg (z : Fin m) : range (Sum.elim w (x (pfun z).1)) ⊆ range g := by
    rintro _ ⟨v,rfl⟩; rcases v with q|q
    · exact ⟨Sum.inl q,rfl⟩
    · exact ⟨Sum.inr ((e z).1,q),rfl⟩
  have H := out_generator_count hL c (u ∘ pfun) (hu.comp hp') g _ hj
    (fun z i => hsg z (h1 _ _)) (fun z i => hsg z (h2 _ _)) (fun z => ⟨.inr (z,j z), rfl⟩)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at H
  have heq : a*m = s*(a*b) := by rw [hm]; dsimp [s]; ring
  rw [heq] at H; dsimp [s] at H; omega

/-- Failure of finite avoidance in an unbounded sequence of fields would give
uncountably many patches over an ultrapower. -/
lemma escapes_sequence {F : ℕ → Type} [∀ n, Field (F n)] {K k : Type} [Field K] [Field k]
    [Algebra k (Lim K)] [Countable k] (emb : ∀ n, F n →+* K) (large : ∀ n, Pre n ↪ F n)
    {a d b r m L : ℕ} (hm : m = (r*b+1)*b) (hL : (m*m)*d < L) :
    ∃ (n : ℕ) (c : Par a m L → F n), ¬ Patches (P := Pre n) b r (out (d := d) c) := by
  classical
  by_contra! h
  obtain ⟨c,hc⟩ := lim_exists_independent (k := k) (I := Par a m L) emb large
  choose w x u hx hu h1 h2 using fun n => h n (c n)
  let w' (i : Fin r × Fin b) := lim emb (fun n => w n i)
  let x' (S : Set ℕ) (i : Fin a × Fin b) := lim emb (fun n => x n (pref S n) i)
  let idx (p : Set ℕ × Fin b) (n : ℕ) := (pref p.1 n, p.2)
  let u' (p : Set ℕ × Fin b) (j : Fin d) := lim emb (fun n => u n (idx p n) j)
  have hx' : Injective x' := lim_injective emb pref (fun _ _ => pref_separates) x hx
  have hu' : Injective u' := lim_injective emb idx (fun p q he => Prod.ext (pref_separates (he.mono fun _ h => congrArg Prod.fst h)) (congrArg (fun t : Pre (he.exists.choose) × Fin b => t.2) he.exists.choose_spec)) u hu
  have hmem (p : Set ℕ × Fin b) (f : ∀ n, F n) (hm : ∀ n, f n ∈ range (Sum.elim (w n) (x n (idx p n).1))) :
      lim emb f ∈ range (Sum.elim w' (x' p.1)) := by
    obtain ⟨z,hz⟩ := lim_mem_range emb _ _ hm
    refine ⟨z,?_⟩; cases z <;> exact hz
  apply not_uncountable_patches (k := k) (P := Set ℕ) hm hL _ hc
  refine ⟨w', x', u', hx', hu', fun z j => ?_, fun z i => ?_⟩
  · exact hmem z _ fun n => h1 n _ j
  · rw [← lim_out]
    exact hmem z _ fun n => h2 n _ i

abbrev lengthA (b r : ℕ) := (r*b+1)*b
abbrev lengthB (d b r : ℕ) := let m := lengthA b r; (m*m)*d+1
abbrev Params (a d b r : ℕ) := Par a (lengthA b r) (lengthB d b r)

/-- For all sufficiently large fields of fixed characteristic there is a polynomial graph with
no large disjoint patch family. Here we only need the cofinal class of fields of size `2^n`. -/
theorem exists_finite_escape (a b r d : ℕ) :
    ∃ p, ∀ᶠ i : ℕ in atTop, ∃ c : Params a d b r → GaloisField 2 (i+1),
      ¬ Patches (P := Pre p) b r (out (d := d) c) := by
  classical
  by_contra! h
  have hh (p : ℕ) : ∃ i ≥ p, ∀ c : Params a d b r → GaloisField 2 (i+1), Patches (P := Pre p) b r (out (d := d) c) := by
    exact frequently_atTop.mp (h p) p
  choose n hn hbad using hh
  let F (i : ℕ) := GaloisField 2 (n i+1)
  let K := AlgebraicClosure (ZMod 2)
  let emb (i : ℕ) : F i →+* K := (IsAlgClosed.lift (R := ZMod 2) (S := F i) (M := K)).toRingHom
  let alg : Algebra (ZMod 2) (Lim K) := (((Germ.coeRingHom (R := K) ulim).comp (Pi.constRingHom ℕ K)).comp (algebraMap (ZMod 2) K)).toAlgebra
  have large (i : ℕ) : Nonempty (Pre i ↪ F i) := by
    let := Fintype.ofFinite (F i)
    apply Function.Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card (α := F i), GaloisField.card (n := n i+1) 2 (by omega)]
    simp only [Pre, Fintype.card_set, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by have := hn i; omega)
  obtain ⟨i,c,hno⟩ := escapes_sequence (k := ZMod 2) (a := a) (b := b) (r := r) (d := d) (L := lengthB d b r) emb (fun i => (large i).some) rfl (Nat.lt_succ_self _)
  exact hno (hbad i c)

end
end Erdos571.Generic
