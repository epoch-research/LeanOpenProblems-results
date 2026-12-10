import Submission.PowerLowerCharts
import Submission.Pattern

/-! Realization of the interpolation charts by actual edge slots of clean powers.
Both parts carry `B ⊕ I` scalar coordinates; the right part stores the `B`
coordinates (its prefix) separately from the `I` coordinates (its output). -/

namespace E571.PowerLower
noncomputable section
open SimpleGraph CleanPowerLowerCore MvPolynomial
open scoped Classical

abbrev HostVertex (B I K : Type) := ((B ⊕ I) → K) ⊕ (B → K) × (I → K)

/-- Scalar coordinates of either tag, in the same slot type. -/
def label {B I K : Type} : HostVertex B I K → (B ⊕ I) → K
  | .inl x => x
  | .inr (u,y) => Sum.elim u y

def tag {B I K : Type} : HostVertex B I K → Bool := Sum.elim (fun _ => false) (fun _ => true)

private theorem eq_of_tag_label {B I K : Type} {a b : HostVertex B I K}
    (ht : tag a = tag b) (hx : label a = label b) : a = b := by
  cases a with
  | inl x => cases b with
    | inl x' => exact congrArg Sum.inl hx
    | inr p => contradiction
  | inr p => cases b with
    | inl x => contradiction
    | inr p' =>
      apply congrArg Sum.inr
      exact Prod.ext (funext fun j => congrFun hx (.inl j)) (funext fun j => congrFun hx (.inr j))

/-- Reindex all key coordinates by a single interval for moment-curve projection. -/
def pack {B I K : Type} {d : ℕ} (order : Fin d ≃ (B ⊕ I) ⊕ B)
    (x : (B ⊕ I) → K) (u : B → K) : Fin d → K := Sum.elim x u ∘ order

def sampleFun {B I K : Type} [CommSemiring K] {n m d : ℕ} (order : Fin d ≃ (B ⊕ I) ⊕ B)
    (c : Coeff I n m → K) (x : (B ⊕ I) → K) (u : B → K) : I → K :=
  sample c (pack order x u)

/-- The `m` labelled slots of a pattern are distinct even as undirected edges. -/
private theorem edgeSlots_injective {V F : Type} (A : Pat V F) :
    Function.Injective (fun e => s(A.l e, A.r e)) := by
  intro e e' he
  rcases Sym2.eq_iff.mp he with ⟨hl,hr⟩ | ⟨hl,_⟩
  · exact A.uniq (Prod.ext hl hr)
  · have := A.sl e
    rw [hl, A.sr] at this
    contradiction

/-- Orient a pattern edge by the *actual host tags*, regardless of the pattern's
fixed bipartition. Its right endpoint is determined by its key. -/
private theorem orient {V F B I K : Type} (A : Pat V F) (z : V ↪ HostVertex B I K)
    (f : ((B ⊕ I) → K) → (B → K) → (I → K)) (e : F)
    (he : (host f).Adj (z (A.l e)) (z (A.r e))) :
    ∃ L H : V, ∃ (x : (B ⊕ I) → K) (u : B → K), s(L,H) = s(A.l e,A.r e) ∧
      z L = .inl x ∧ z H = .inr (u,f x u) := by
  have hem := (mem_edgeSet _).mpr he
  rw [host_edgeSet] at hem
  obtain ⟨⟨x,u⟩, hxu⟩ := hem
  rcases Sym2.eq_iff.mp hxu with ⟨hL,hH⟩ | ⟨hL,hH⟩
  · exact ⟨A.l e, A.r e, x, u, rfl, hL.symm, hH.symm⟩
  · exact ⟨A.r e, A.l e, x, u, Sym2.eq_swap, hL.symm, hH.symm⟩

/-- `Q` vanishes on the markers of every wired realization with distinct keys. -/
def Certificate {I K : Type} [CommRing K] {n m t : ℕ} (S : Type) (d : ℕ)
    (c : Coeff I n m → K) (Q : MvPolynomial (Fin t) K) : Prop :=
  ∀ (key : Fin m → Fin d → S) (out : Fin m → I → S) (mark : Fin t → S) (x : S → K),
    Function.Injective (fun e => x ∘ key e) →
    (∀ e i, sample c (x ∘ key e) i = x (out e i)) → eval (x ∘ mark) Q = 0

/-- Enumerating the edges of an actual copy gives one of the finite wirings in
the certificate. Each vertex supplies only a single vector of scalar parameters. -/
theorem eval_copy {V F B I K : Type} [Field K] {n m d t : ℕ} (A : Pat V F)
    (slots : Fin m ≃ F) (order : Fin d ≃ (B ⊕ I) ⊕ B) (c : Coeff I n m → K)
    (Q : MvPolynomial (Fin t) K) (hQ : Certificate (V × (B ⊕ I)) d c Q)
    (z : V ↪ HostVertex B I K) (hedge : ∀ e, (host (sampleFun order c)).Adj (z (A.l e)) (z (A.r e)))
    (marker : Fin t → V) (j : B ⊕ I) : eval (fun s => label (z (marker s)) j) Q = 0 := by
  classical
  choose L H x u hp hL hH using fun e : Fin m => orient A z _ (slots e) (hedge _)
  let key (e : Fin m) : Fin d → V × (B ⊕ I) :=
    Sum.elim (fun k => (L e,k)) (fun k => (H e,.inl k)) ∘ order
  let out (e : Fin m) (i : I) : V × (B ⊕ I) := (H e,.inr i)
  let v (w : V × (B ⊕ I)) : K := label (z w.1) w.2
  have readKey (e : Fin m) : v ∘ key e = pack order (x e) (u e) := by
    funext k
    cases h : order k <;> simp [Function.comp_apply, key, pack, h, v, hL, hH, label]
  have readOut (e : Fin m) (i : I) : sample c (v ∘ key e) i = v (out e i) := by
    rw [readKey]; simp [v, out, hH, label, sampleFun]
  apply hQ key out (fun s => (marker s,j)) v _ readOut
  intro a b hab
  have hk : pack order (x a) (u a) = pack order (x b) (u b) := (readKey a).symm.trans (hab.trans (readKey b))
  have hx : x a = x b := funext fun k => by simpa [pack] using congrFun hk (order.symm (.inl k))
  have hu : u a = u b := funext fun k => by simpa [pack] using congrFun hk (order.symm (.inr k))
  have hl : L a = L b := z.injective (by rw [hL, hL, hx])
  have hh : H a = H b := z.injective (by rw [hH, hH, hx, hu])
  exact slots.injective (edgeSlots_injective A ((hp a).symm.trans (by rw [hl, hh, hp])))

/-- Restriction to any ordered selection of copies preserves all the shared roots. -/
private def reindex {R U : Type} {h t : ℕ} (idx : Fin t ↪ Fin h) :
    (R ⊕ Fin t × U) ↪ (R ⊕ Fin h × U) :=
  (Function.Embedding.refl _).sumMap (idx.prodMap (Function.Embedding.refl _))

private theorem reindex_powMap {R U : Type} {h t : ℕ} (idx : Fin t ↪ Fin h) (s : Fin t) (v : R ⊕ U) :
    reindex idx (powMap s v) = powMap (idx s) v := by cases v <;> rfl

/-- A copy of the whole power is a clean family. Every ordered subfamily of `t`
copies satisfies the marker relation, even if its edges' host orientations differ. -/
theorem powerPacking {R U E B I K : Type} [Fintype B] [Fintype I] [Field K] {n m d h t : ℕ}
    (P : Root R U E) (star : U) (slots : Fin m ≃ Fin t × E) (order : Fin d ≃ (B ⊕ I) ⊕ B)
    (c : Coeff I n m → K) (Q : MvPolynomial (Fin t) K) (hQ : Q ≠ 0)
    (hc : Certificate ((R ⊕ Fin t × U) × (B ⊕ I)) d c Q)
    (f : (P.power h).graph.Copy (host (sampleFun order c))) :
    h ≤ 2 * (Q * diag t).totalDegree ^ Fintype.card (B ⊕ I) := by
  classical
  let marked (s : Fin h) : HostVertex B I K := f (.inr (s,star))
  have hm : Function.Injective marked := by
    intro i j hij
    exact congrArg Prod.fst (Sum.inr.inj (f.injective hij))
  have hi (a b : Fin h) (ht : tag (marked a) = tag (marked b)) (hl : label (marked a) = label (marked b)) :
      a = b := hm (eq_of_tag_label ht hl)
  suffices H : Fintype.card (Fin h) ≤ _ by simpa only [Fintype.card_fin] using H
  apply boundedTaggedLabels Q hQ (tag ∘ marked) (label ∘ marked) hi
  intro j idx
  let z : (R ⊕ Fin t × U) ↪ HostVertex B I K := (reindex idx).trans f.toEmbedding
  have hedge (e : Fin t × E) : (host (sampleFun order c)).Adj (z ((P.power t).l e)) (z ((P.power t).r e)) := by
    let g : Fin h × E := (idx e.1,e.2)
    have ha : (P.power h).graph.Adj ((P.power h).l g) ((P.power h).r g) :=
      (Pat.adj_graph _).mpr ⟨g, Or.inl ⟨rfl,rfl⟩⟩
    change (host _).Adj (f (reindex idx (powMap e.1 (P.l e.2)))) (f (reindex idx (powMap e.1 (P.r e.2))))
    rw [reindex_powMap, reindex_powMap]
    exact f.toHom.map_rel' ha
  exact eval_copy (P.power t) slots order c Q hc z hedge (fun s => .inr (s,star)) j

/-- Counts for the two tagged parts, including an empty prefix index type. -/
theorem host_counts {B I : Type} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I] {p n m d : ℕ} [Fact p.Prime]
    (order : Fin d ≃ (B ⊕ I) ⊕ B) (c : Coeff I n m → ZMod p) :
    Fintype.card (HostVertex B I (ZMod p)) = 2 * p ^ Fintype.card (B ⊕ I) ∧
      (host (sampleFun order c)).edgeFinset.card = p ^ (Fintype.card (B ⊕ I) + Fintype.card B) := by
  classical
  constructor
  · simp [HostVertex, two_mul, pow_add]
  · rw [host_edges]; simp [pow_add]

end
end E571.PowerLower
