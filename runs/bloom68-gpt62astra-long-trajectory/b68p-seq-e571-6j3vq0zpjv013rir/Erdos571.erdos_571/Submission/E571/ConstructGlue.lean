import Submission.E571.ConstructCounts

/-! Gluing commutes with substitution, on vertices *and* on named oriented edges. -/
namespace E571.Construct
open Function SimpleGraph

/-- A core tag has value zero, even when the edge or vertex was supplied as a tagged input. -/
lemma tag_core_val {c : Bool} {t : ℕ} (i : Rooted.Tag c t) :
    (if c then 0 else i.val) = i.val := by
  cases c
  · rfl
  · have hi : i.val < 1 := i.isLt
    change 0 = i.val; omega

lemma tagMap_val {c d : Bool} {t : ℕ} (h : c = true → d = true) (i : Rooted.Tag c t) :
    (Rooted.tagMap t h i).val = if d then 0 else i.val := by
  cases d <;> simp [Rooted.tagMap]

private lemma powerA_val {R : Rooted} {t : ℕ} (e : (R.power t).E) :
    ((R.power t).a e).2.val = if R.core (R.P.a e.1) then 0 else e.2.val := by
  cases h : R.core (R.P.a e.1) <;> simp [Rooted.power,Rooted.tagMap,h]

private lemma powerB_val {R : Rooted} {t : ℕ} (e : (R.power t).E) :
    ((R.power t).b e).2.val = if R.core (R.P.b e.1) then 0 else e.2.val := by
  cases h : R.core (R.P.b e.1) <;> simp [Rooted.power,Rooted.tagMap,h]

/-- Extensionality for the dependent vertex names: it suffices to compare ordinary tag values. -/
lemma powV_ext {R : Rooted} {t : ℕ} {x y : (R.power t).V} (hv : x.1 = y.1)
    (hi : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨u,i⟩; rcases y with ⟨v,j⟩; change u = v at hv; subst v
  obtain rfl : i = j := Fin.ext hi
  rfl

section
variable (R : Rooted) (k t : ℕ)

private def dropV : (R.power t).PatchV k → R.P.PatchV k
  | .inl v => old v.1
  | .inr (.inl s) => pin R.P k s
  | .inr (.inr (e,j)) => inner e.1 j

private def indexV : (R.power t).PatchV k → ℕ
  | .inl v => v.2.val
  | .inr (.inl _) => 0
  | .inr (.inr (e,_)) => e.2.val

private def dropE : PatchE (R.power t) k → PatchE R.P k
  | .inl v => .inl v.1
  | .inr (e,j) => .inr (e.1,j)

private def indexE : PatchE (R.power t) k → ℕ
  | .inl v => v.2.val
  | .inr (e,_) => e.2.val

/-- Exchange the location of the slice index with the vertex constructor. In particular a pin has
no index, while a path interior carries the index of its old edge. -/
def vertexEquiv : (patch (R.power t) k).V ≃ ((subst R k).power t).V where
  toFun v := ⟨dropV R k t v, ⟨indexV R k t v, by
    rcases v with u|(_|⟨e,j⟩)
    · exact u.2.isLt
    · exact Nat.zero_lt_one
    · exact e.2.isLt⟩⟩
  invFun
    | ⟨.inl u,i⟩ => old ⟨u,i⟩
    | ⟨.inr (.inl s),_⟩ => pin (R.power t) k s
    | ⟨.inr (.inr (e,j)),i⟩ => inner ⟨e,i⟩ j
  left_inv := by rintro (⟨u,i⟩|(_|⟨⟨e,i⟩,j⟩)) <;> rfl
  right_inv := by
    rintro ⟨u|(s|⟨e,j⟩),i⟩ <;> first | rfl | skip
    apply powV_ext (R := subst R k) (t := t)
    · rfl
    have hi : i.val < 1 := i.isLt
    change 0 = i.val; omega

/-- The spoke inherits its vertex index; every segment inherits its entire path's edge index. -/
def edgeEquiv : (patch (R.power t) k).E ≃ ((subst R k).power t).E where
  toFun z := ⟨dropE R k t z, ⟨indexE R k t z, by
    rcases z with u|⟨e,j⟩
    · simpa only [dropE,indexE,coreEdge_spoke] using u.2.isLt
    · simpa only [dropE,indexE,coreEdge_segment] using e.2.isLt⟩⟩
  invFun
    | ⟨.inl u,i⟩ => .inl ⟨u,⟨i.val,by simpa only [coreEdge_spoke] using i.isLt⟩⟩
    | ⟨.inr (e,j),i⟩ => .inr (⟨e,⟨i.val,by simpa only [coreEdge_segment] using i.isLt⟩⟩,j)
  left_inv := by rintro (⟨u,i⟩|⟨⟨e,i⟩,j⟩) <;> rfl
  right_inv := by rintro ⟨u|⟨e,j⟩,i⟩ <;> rfl

private lemma drop_node (e : (R.power t).E) (i : Fin (k+1)) :
    dropV R k t (node (R.power t) k e i) = node R.P k e.1 i := by
  unfold node; split_ifs <;> rfl

private lemma index_node (e : (R.power t).E) (i : Fin (k+1)) :
    indexV R k t (node (R.power t) k e i) = if mark R k (node R.P k e.1 i) then 0 else e.2.val := by
  by_cases h₀ : i.val = 0
  · simp only [node,dif_pos h₀]; exact powerA_val e
  · by_cases h₁ : i.val = k
    · simp only [node,dif_neg h₀,dif_pos h₁]; exact powerB_val e
    · simp only [node,dif_neg h₀,dif_neg h₁]; exact (tag_core_val e.2).symm

private lemma drop_color (v : (R.power t).PatchV k) :
    color R.P k (dropV R k t v) = color (R.power t) k v := by
  rcases v with u|(_|⟨e,j⟩) <;> rfl

lemma vertexEquiv_side (v : (patch (R.power t) k).V) :
    ((subst R k).power t).side (vertexEquiv R k t v) = (patch (R.power t) k).side v :=
  drop_color R k t v

private lemma drop_left (z : PatchE (R.power t) k) :
    dropV R k t (left (R.power t) k z) = left R.P k (dropE R k t z) := by
  rcases z with u|⟨e,j⟩
  · rfl
  · exact drop_node ..

private lemma drop_right (z : PatchE (R.power t) k) :
    dropV R k t (right (R.power t) k z) = right R.P k (dropE R k t z) := by
  rcases z with u|⟨e,j⟩
  · rfl
  · exact drop_node ..

private lemma index_left (z : PatchE (R.power t) k) :
    indexV R k t (left (R.power t) k z) =
    if mark R k (left R.P k (dropE R k t z)) then 0 else indexE R k t z := by
  rcases z with u|⟨e,j⟩
  · rfl
  · exact index_node ..

private lemma index_right (z : PatchE (R.power t) k) :
    indexV R k t (right (R.power t) k z) =
    if mark R k (right R.P k (dropE R k t z)) then 0 else indexE R k t z := by
  rcases z with u|⟨e,j⟩
  · exact (tag_core_val u.2).symm
  · exact index_node ..

private lemma drop_color_left (z : PatchE (R.power t) k) :
    color R.P k (left R.P k (dropE R k t z)) = color (R.power t) k (left (R.power t) k z) := by
  rw [←drop_left]; exact drop_color ..

lemma vertexEquiv_a (z : PatchE (R.power t) k) :
    vertexEquiv R k t ((patch (R.power t) k).a z) =
      ((subst R k).power t).a (edgeEquiv R k t z) := by
  apply powV_ext
  · change dropV R k t (orientedA (R.power t) k z) = orientedA R.P k (dropE R k t z)
    unfold orientedA; rw [drop_color_left]; split <;> first | exact drop_left .. | exact drop_right ..
  · rw [powerA_val]
    change indexV R k t (orientedA (R.power t) k z) = if mark R k (orientedA R.P k (dropE R k t z)) then 0 else indexE R k t z
    unfold orientedA; rw [drop_color_left]; split <;> first | exact index_left .. | exact index_right ..

lemma vertexEquiv_b (z : PatchE (R.power t) k) :
    vertexEquiv R k t ((patch (R.power t) k).b z) =
      ((subst R k).power t).b (edgeEquiv R k t z) := by
  apply powV_ext
  · change dropV R k t (orientedB (R.power t) k z) = orientedB R.P k (dropE R k t z)
    unfold orientedB; rw [drop_color_left]; split <;> first | exact drop_left .. | exact drop_right ..
  · rw [powerB_val]
    change indexV R k t (orientedB (R.power t) k z) = if mark R k (orientedB R.P k (dropE R k t z)) then 0 else indexE R k t z
    unfold orientedB; rw [drop_color_left]; split <;> first | exact index_left .. | exact index_right ..

private def namedIso (P Q : Pattern) (v : P.V ≃ Q.V) (e : P.E ≃ Q.E)
    (ha : ∀ z, v (P.a z) = Q.a (e z)) (hb : ∀ z, v (P.b z) = Q.b (e z)) : P.graph ≃g Q.graph where
  toEquiv := v
  map_rel_iff' := by
    intro u w; constructor
    · rintro ⟨f,h⟩; obtain ⟨z,rfl⟩ := e.surjective f
      exact ⟨z, by simpa only [←ha,←hb,Equiv.apply_eq_iff_eq] using h⟩
    · rintro ⟨z,h⟩; exact ⟨e z, by simpa only [←ha,←hb,Equiv.apply_eq_iff_eq] using h⟩

/-- Substituting a slice and then gluing its marked power gives precisely the ordinary subdivision
with two apices of the glued graph. This works even for zero slices. -/
def powerIso : ((subst R k).power t).graph ≃g (patch (R.power t) k).graph :=
  (namedIso _ _ (vertexEquiv R k t) (edgeEquiv R k t) (vertexEquiv_a R k t) (vertexEquiv_b R k t)).symm

end
end E571.Construct
