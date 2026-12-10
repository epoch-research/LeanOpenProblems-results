import Submission.Lower.Base

/-! # Grid hosts avoiding large rooted powers -/

namespace RootPow571
open SimpleGraph Function

namespace SafeAux
noncomputable section

private abbrev Row (t b : ℕ) := Fin t × Fin b
private abbrev Pos (r a t b : ℕ) := PowV r a t × Fin b
private abbrev Input (s a : ℕ) := Fin (s+a) ⊕ Fin s
private abbrev Pattern (t b : ℕ) := (Row t b → Bool) × Fin b

private def endAt {r a b t : ℕ} (l : Fin b → Old r a) (e : Row t b) : PowV r a t :=
  petal e.1 (l e.2)

private def forgetPetal {r a t : ℕ} : PowV r a t → Old r a := Sum.map id Prod.snd

private theorem forget_petal {r a t : ℕ} (j : Fin t) (v : Old r a) :
    forgetPetal (petal j v) = v := by cases v <;> rfl

private theorem petal_adj {r a b L : ℕ} {l u : Fin b → Old r a} (hv : Valid l u)
    (j : Fin L) (i : Fin b) : (power l u L).Adj (petal j (l i)) (petal j (u i)) := by
  rw [power, fromEdgeSet_adj]
  refine ⟨⟨(j,i), rfl⟩, fun h => hv.1 i ?_⟩
  simpa only [forget_petal] using congrArg forgetPetal h

/-- Forgetting the petal recovers the old edge. Its endpoints cannot swap (no loops),
so the equality at a nonroot endpoint recovers the petal index as well. -/
private theorem row_injective {r a b t : ℕ} {l u : Fin b → Old r a} (hv : Valid l u) :
    Injective (fun e : Row t b => s(endAt l e, endAt u e)) := by
  rintro ⟨j,i⟩ ⟨k,i'⟩ h
  change s(petal j (l i), petal j (u i)) = s(petal k (l i'), petal k (u i')) at h
  have hi : i = i' := hv.2.1 <| by
    simpa only [Sym2.map_mk, forget_petal] using congrArg (Sym2.map forgetPetal) h
  subst i'
  rcases Sym2.eq_iff.mp h with ⟨hl,hu⟩ | ⟨hl,_⟩
  · suffices j = k by rw [this]
    rcases hv.2.2 i with ⟨v,hv⟩ | ⟨v,hv⟩
    · rw [hv] at hl
      exact congrArg Prod.fst (Sum.inr.inj hl)
    · rw [hv] at hu
      exact congrArg Prod.fst (Sum.inr.inj hu)
  · exact (hv.1 i (by simpa only [forget_petal] using congrArg forgetPetal hl)).elim

/-- Selecting petals fixes the roots and changes just the petal index on nonroots. -/
private def reindex {r a t L : ℕ} (g : Fin t → Fin L) : PowV r a t → PowV r a L :=
  Sum.map id (Prod.map g id)

private theorem reindex_petal {r a t L : ℕ} (g : Fin t → Fin L) (j : Fin t) (v : Old r a) :
    reindex g (petal j v) = petal (g j) v := by cases v <;> rfl

private theorem reindex_injective {r a t L : ℕ} {g : Fin t → Fin L} (hg : Injective g) :
    Injective (reindex (r := r) (a := a) g) := injective_id.sumMap (hg.prodMap injective_id)

private def pick {X : Type} (d : Bool) (v w : X) : X := if d then v else w

private theorem pick_pair {X : Type} (d : Bool) (v w : X) :
    s(pick d v w, pick d w v) = s(v,w) := by
  cases d
  · exact Sym2.eq_swap
  · rfl

/-- The row input is the entire left vertex followed by the prefix of the right one. -/
private def inp {r a s t : ℕ} (l u : Fin (s+a) → Old r a) (p : Pattern t (s+a))
    (e : Row t (s+a)) : Input s a → Pos r a t (s+a) :=
  Sum.elim (fun k => (pick (p.1 e) (endAt l e) (endAt u e), k))
    (fun i => (pick (p.1 e) (endAt u e) (endAt l e), i.castAdd a))

private def out {r a s t : ℕ} (l u : Fin (s+a) → Old r a) (p : Pattern t (s+a))
    (e : Row t (s+a)) (o : Fin a) : Pos r a t (s+a) :=
  (pick (p.1 e) (endAt u e) (endAt l e), o.natAdd s)

private def proj {r a b t : ℕ} (v₀ : Fin a) (p : Pattern t b) (j : Fin t) : Pos r a t b :=
  (.inr (j,v₀), p.2)

private def coords {X : Type} : X ⊕ X → X := Sum.elim id id

private def point {s a : ℕ} {K : Type} (x w : Vec (s+a) K) : Input s a → K :=
  Sum.elim x (fun i => w (i.castAdd a))

private def hostFunction {s a : ℕ} {K : Type} [Field K] (t : ℕ)
    (c : Fin a → Mon (Input s a) (Fintype.card (Row t (s+a))) → K)
    (x : Vec (s+a) K) (w : Vec s K) : Vec a K :=
  coordEval (E := Row t (s+a)) c (Sum.elim x w)

private theorem grid_dimension (r a b : ℕ) :
    Fintype.card (Pos r a (b*r+2) b) + 1 <
      b*r+2 + Fintype.card (Fin a) * Fintype.card (Row (b*r+2) b) := by
  simp only [Pos, Row, PowV, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring_nf
  omega

private theorem orient {s a : ℕ} {K X : Type} {f : Vec (s+a) K → Vec s K → Vec a K}
    (φ : X → HostV a s K) (v w : X) (h : (host f).Adj (φ v) (φ w)) :
    ∃ d : Bool, ∃ x y : Vec (s+a) K,
      φ (pick d v w) = .inl x ∧ φ (pick d w v) = .inr y ∧
      f x (fun i => y (i.castAdd a)) = fun o => y (o.natAdd s) := by
  cases hv : φ v <;> cases hw : φ w <;> rw [hv,hw] at h
  · exact False.elim h
  · exact ⟨true, _, _, hv, hw, h⟩
  · exact ⟨false, _, _, hw, hv, h⟩
  · exact False.elim h

/-- In the host, equal row inputs determine equal ordered endpoints: adjacency
recovers the right suffix from the left vertex and the right prefix. -/
private theorem endpoints_of_point_eq {s a : ℕ} {K : Type}
    {f : Vec (s+a) K → Vec s K → Vec a K} {x w x' w' : Vec (s+a) K}
    (h : f x (fun i => w (i.castAdd a)) = fun o => w (o.natAdd s))
    (h' : f x' (fun i => w' (i.castAdd a)) = fun o => w' (o.natAdd s))
    (he : point x w = point x' w') : x = x' ∧ w = w' := by
  have hx : x = x' := funext fun k => congrFun he (.inl k)
  have hp : (fun i : Fin s => w (i.castAdd a)) = (fun i => w' (i.castAdd a)) :=
    funext fun i => congrFun he (.inr i)
  have hs : (fun o : Fin a => w (o.natAdd s)) = (fun o => w' (o.natAdd s)) := by rw [← h, ← h', hx, hp]
  exact ⟨hx, funext (Fin.addCases (fun i => congrFun hp i) (fun o => congrFun hs o))⟩

/-- A copy on `t` petals realizes the tuple of scalars read at one coordinate
of the distinguished nonroot. Each edge chooses its orientation independently. -/
private theorem realize {r a s t : ℕ} {K : Type} [Field K] {l u : Fin (s+a) → Old r a}
    (hv : Valid l u) (v₀ : Fin a) (k : Fin (s+a))
    (c : Fin a → Mon (Input s a) (Fintype.card (Row t (s+a))) → K)
    (φ : PowV r a t → HostV a s K) (hφ : Injective φ)
    (hAdj : ∀ e : Row t (s+a), (host (hostFunction t c)).Adj (φ (endAt l e)) (φ (endAt u e)))
    (z : Fin t → K) (hz : ∀ i, coords (φ (.inr (i,v₀))) k = z i) :
    ∃ p : Pattern t (s+a), ∃ y : Pos r a t (s+a) → K, (∀ i, y (proj v₀ p i) = z i) ∧
      Injective (fun e i => y (inp l u p e i)) ∧
      ∀ e o, coordEval (E := Row t (s+a)) c (fun i => y (inp l u p e i)) o = y (out l u p e o) := by
  classical
  choose d x w hl hr hf using fun e => orient φ (endAt l e) (endAt u e) (hAdj e)
  let p : Pattern t (s+a) := (d,k)
  let y : Pos r a t (s+a) → K := fun q => coords (φ q.1) q.2
  have hIn (e : Row t (s+a)) : (fun i => y (inp l u p e i)) = point (x e) (w e) := by
    funext i
    cases i with
    | inl m => exact congrArg (fun q : HostV a s K => coords q m) (hl e)
    | inr m => exact congrArg (fun q : HostV a s K => coords q (m.castAdd a)) (hr e)
  refine ⟨p, y, hz, ?_, ?_⟩
  · intro e e' h
    change (fun i => y (inp l u p e i)) = (fun i => y (inp l u p e' i)) at h
    rw [hIn e, hIn e'] at h
    obtain ⟨hx,hw⟩ := endpoints_of_point_eq (hf e) (hf e') h
    apply row_injective hv
    change s(endAt l e, endAt u e) = s(endAt l e', endAt u e')
    rw [← pick_pair (d e), ← pick_pair (d e') (endAt l e') (endAt u e')]
    exact congrArg₂ Sym2.mk (hφ ((hl e).trans ((congrArg Sum.inl hx).trans (hl e').symm)))
      (hφ ((hr e).trans ((congrArg Sum.inr hw).trans (hr e').symm)))
  · intro e o
    rw [hIn e]
    exact (congrFun (hf e) o).trans (congrArg (fun q : HostV a s K => coords q (o.natAdd s)) (hr e)).symm

private def projection {L b : ℕ} {K : Type} (w : Fin L → Vec b K ⊕ Vec b K)
    (k : Fin b) : Finset K := by
  classical exact Finset.univ.image fun j => coords (w j) k

private theorem mem_projection {L b : ℕ} {K : Type} (w : Fin L → Vec b K ⊕ Vec b K)
    (k : Fin b) {z : K} : z ∈ projection w k ↔ ∃ j, coords (w j) k = z := by
  classical simp [projection]

private theorem tag_coords_ext {X : Type} {v w : X ⊕ X} (ht : v.isLeft = w.isLeft)
    (hc : coords v = coords w) : v = w := by cases v <;> cases w <;> simp_all [coords]

/-- A petal is encoded by the side and the coordinate values of one of its vertices. -/
private theorem projection_count {L b B : ℕ} {K : Type} (w : Fin L → Vec b K ⊕ Vec b K)
    (hw : Injective w) (hB : ∀ k, (projection w k).card ≤ B) : L ≤ 2 * B^b := by
  classical
  let C := (k : Fin b) → ↥(projection w k)
  let code (j : Fin L) : Bool × C :=
    ((w j).isLeft, fun k => ⟨coords (w j) k, (mem_projection w k).2 ⟨j,rfl⟩⟩)
  have hcode : Injective code := by
    intro i j h
    apply hw
    apply tag_coords_ext (congrArg Prod.fst h)
    exact funext fun k => congrArg (fun c : Bool × C => (c.2 k).val) h
  have hC : Fintype.card C ≤ B^b := by
    simpa only [C, Fintype.card_pi, Fintype.card_coe, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_pow_card Finset.univ (fun k => (projection w k).card) B (fun k _ => hB k)
  calc
    L = Fintype.card (Fin L) := by simp
    _ ≤ Fintype.card (Bool × C) := Fintype.card_le_of_injective code hcode
    _ = 2 * Fintype.card C := by rw [Fintype.card_prod, Fintype.card_bool]
    _ ≤ 2 * B^b := Nat.mul_le_mul_left 2 hC

end
end SafeAux

open SafeAux

/-- The interpolation grid bound supplies hosts avoiding every sufficiently large
power of the given valid rooted graph, uniformly over sufficiently large fields. -/
theorem exists_safe (grid : GridPrinciple) {a s r : ℕ} (ha : 0 < a)
    (l u : Fin (s+a) → Old r a) (hv : Valid l u) :
    ∃ L₀ N : ℕ, ∀ L ≥ L₀, Safe l u L N := by
  classical
  let b := s+a
  let t := b*r+2
  let v₀ : Fin a := ⟨0,ha⟩
  obtain ⟨B,N,hBN⟩ := grid (t := t) (I := Input s a) (O := Fin a) (E := Row t b)
    (V := Pos r a t b) (P := Pattern t b) (grid_dimension r a b) (inp l u) (out l u) (proj v₀)
  refine ⟨2 * B^b + 1, N, ?_⟩
  intro L hL K _ _ _ hK
  obtain ⟨c,hc⟩ := hBN K hK
  refine ⟨hostFunction t c, ?_⟩
  rintro ⟨F⟩
  let w (j : Fin L) : HostV a s K := F (.inr (j,v₀))
  have hw : Injective w := by
    intro i j h
    exact congrArg Prod.fst (Sum.inr.inj (F.injective h))
  have hB (k : Fin b) : (projection w k).card ≤ B := by
    apply hc
    intro z hz hm
    choose g hgz using fun i => (mem_projection w k).1 (hm i)
    have hg : Injective g := by
      intro i j h
      apply hz
      rw [← hgz i, ← hgz j, h]
    let φ (v : PowV r a t) : HostV a s K := F (reindex g v)
    refine realize hv v₀ k c φ (F.injective.comp (reindex_injective hg)) ?_ z hgz
    intro e
    change (host (hostFunction t c)).Adj (F (reindex g (petal e.1 (l e.2))))
      (F (reindex g (petal e.1 (u e.2))))
    rw [reindex_petal, reindex_petal]
    exact F.toHom.map_adj (petal_adj hv (g e.1) e.2)
  have hcount : L ≤ 2 * B^b := projection_count w hw hB
  exact (Nat.not_succ_le_self _) (hL.trans hcount)

end RootPow571
