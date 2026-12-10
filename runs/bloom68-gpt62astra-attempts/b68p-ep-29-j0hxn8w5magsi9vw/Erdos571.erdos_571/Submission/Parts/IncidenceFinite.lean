import Submission.Parts.IncidenceGraph

/-! Finite restrictions and their edge counts, with padding inside the infinite free host. -/
noncomputable section
namespace ET.LowerBound
open MvPolynomial

variable {U A K : Type}

/-- One distinct unordered edge for every assignment of the input coordinates. -/
def inputEdge (f : (Input U A → K) → A → K) : (Input U A → K) ↪ (hostGraph f).edgeSet := by
  let left (x : Input U A → K) : Host U A K := (false, x ∘ Sum.inl)
  let right (x : Input U A → K) : Host U A K := (true, Sum.elim (x ∘ Sum.inr) (f x))
  have hj (x : Input U A → K) : joint (left x).2 (right x).2 = x := by funext i; cases i <;> rfl
  have hne (x y : Input U A → K) : left x ≠ right y := fun h => Bool.false_ne_true (congrArg Prod.fst h)
  have ha (x : Input U A → K) : (hostGraph f).Adj (left x) (right x) :=
    ⟨hne x x, Or.inl ⟨rfl,rfl,fun a => by rw [hj]; rfl⟩⟩
  refine ⟨fun x => ⟨s(left x, right x), ha x⟩, ?_⟩
  intro x y h
  rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨hl, hr⟩ | ⟨hl, _⟩
  · rw [← hj x, ← hj y, hl, hr]
  · exact (hne x y hl).elim

/-- Any finite graph contained in an infinite `H`-free graph supplies the same
 lower bound on *all* larger vertex counts. Padding within the host also handles
 isolated vertices of `H`. -/
theorem edges_le_extremal_of_copy {V W X : Type} [Fintype V] [Infinite X]
    {H : SimpleGraph W} {G : SimpleGraph X} (hG : H.Free G) (F : SimpleGraph V) [DecidableRel F.Adj]
    (e : F.Copy G) {n : ℕ} (hn : Fintype.card V ≤ n) : F.edgeFinset.card ≤ SimpleGraph.extremalNumber n H := by
  classical
  obtain ⟨S, hs, hc⟩ := Infinite.exists_superset_card_eq (Finset.univ.map e.toEmbedding) n (by simpa using hn)
  let F' := G.induce (S : Set X)
  let e' : F.Copy F' := ⟨⟨fun x => ⟨e x, hs (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩)⟩,
    fun {_ _} h => e.toHom.map_rel' h⟩, fun _ _ h => e.injective (congrArg Subtype.val h)⟩
  have hf : H.Free F' := fun ⟨g⟩ => hG ⟨(SimpleGraph.Copy.induce G _).comp g⟩
  have h := SimpleGraph.card_edgeFinset_le_extremalNumber hf
  rw [show Fintype.card (S : Set X) = n from (Fintype.card_coe S).trans hc] at h
  rw [SimpleGraph.edgeFinset_card]
  exact (Fintype.card_le_of_embedding e'.mapEdgeSet).trans (by simpa only [SimpleGraph.card_edgeSet] using h)

/-- Restricting the coordinate functions to a finite subfield gives an honest copy
 in the infinite incidence graph. -/
theorem restricted_bound [Field K] [Infinite K] [Fintype U] [Fintype A] [Nonempty A]
    {W : Type} {H : SimpleGraph W} (f : A → MvPolynomial (Input U A) K)
    (h : H.Free (hostGraph fun x a => eval x (f a))) (S : Subfield K) [Fintype S]
    (hs : ∀ a i, i ∈ (f a).support → (f a).coeff i ∈ S) {n : ℕ}
    (hn : 2 * (Fintype.card S) ^ Fintype.card (Space U A) ≤ n) :
    (Fintype.card S) ^ Fintype.card (Input U A) ≤ SimpleGraph.extremalNumber n H := by
  classical
  let g (x : Input U A → S) (a : A) : S := ⟨eval (fun i => (x i : K)) (f a),
    MvPolynomial.eval_mem (hs a) (fun i => (x i).2)⟩
  let v (x : Host U A S) : Host U A K := (x.1, fun b => (x.2 b : K))
  have hv : Function.Injective v := by
    intro x y hxy
    refine Prod.ext (congrArg (fun z : Host U A K => z.1) hxy) (funext fun b => Subtype.ext ?_)
    exact congrArg (fun z : Host U A K => z.2 b) hxy
  have hr {x y : Host U A S} (hr : Row g x y) : Row (fun z a => eval z (f a)) (v x) (v y) := by
    refine ⟨hr.1, hr.2.1, fun a => ?_⟩
    have hj : joint (v x).2 (v y).2 = fun i => ((joint x.2 y.2 i : S) : K) := by funext i; cases i <;> rfl
    rw [hj]; exact congrArg Subtype.val (hr.2.2 a)
  let e : (hostGraph g).Copy (hostGraph fun x a => eval x (f a)) :=
    ⟨⟨v, fun {_ _} h => ⟨hv.ne h.1, h.2.imp hr hr⟩⟩, hv⟩
  have he := edges_le_extremal_of_copy h (hostGraph g) e (by simpa [Host] using hn)
  have hcard := Fintype.card_le_of_embedding (inputEdge g)
  simpa only [Fintype.card_fun, SimpleGraph.card_edgeSet] using hcard.trans (by simpa only [SimpleGraph.card_edgeSet] using he)

end ET.LowerBound
