import Submission.UniversalSubdivision

/-!
# The genuine single-power embedding for `Q` and `J`

There is no analytic extremal theorem here.  The source is the actual
rooted disjoint power, and the target is the two-apex subdivision of the
actual old rooted power.  Independent old roots ensure that no old edge is
shared by two petals; this is precisely what makes the map injective.
-/

open Finset SimpleGraph
open scoped Classical
open E571RootedPower

namespace E571UniversalSubdivision

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Fold the old powered graph onto its pattern and retain the old side. -/
def powerSide (c : W → Bool) (U : Finset W) (p : ℕ) : E571RootedPower.Vertex U p → Bool :=
  fun x => c (fold U p x)

@[simp] theorem powerSide_copy (c : W → Bool) (U : Finset W) (p : ℕ)
    (i : Fin p) (w : W) : powerSide c U p (vertexCopy U p i w) = c w := by
  simp [powerSide]

theorem powerSide_proper (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (p : ℕ)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    ∀ ⦃x y⦄, (E571RootedPower.graph F U p).Adj x y →
      powerSide c U p x ≠ powerSide c U p y := by
  rintro x y ⟨i,a,b,hab,rfl,rfl⟩
  simpa using hc hab

/-- The old edge in a given petal, with orientation preserved by folding. -/
noncomputable def edgeLift (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (p : ℕ) (i : Fin p) (e : Edge F c) :
    Edge (E571RootedPower.graph F U p) (powerSide c U p) :=
  ⟨(vertexCopy U p i (left e), vertexCopy U p i (right e)),
    ⟨i, left e, right e, edge_adj e, rfl, rfl⟩,
    by simpa using edge_left_color e,
    by simpa using edge_right_color e⟩

@[simp] theorem edgeLift_left (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (p : ℕ) (i : Fin p) (e : Edge F c) :
    left (edgeLift F c U p i e) = vertexCopy U p i (left e) := rfl

@[simp] theorem edgeLift_right (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (p : ℕ) (i : Fin p) (e : Edge F c) :
    right (edgeLift F c U p i e) = vertexCopy U p i (right e) := rfl

/-- An old edge belongs to a unique petal when old roots are independent.
This prevents the private subdivision vertices from being identified. -/
theorem edgeLift_injective (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (p : ℕ) (hcover : RootCover F U) :
    Function.Injective (fun z : Fin p × Edge F c => edgeLift F c U p z.1 z.2) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  have hl : vertexCopy U p i (left e) = vertexCopy U p j (left f) := by
    simpa using congrArg left h
  have hr : vertexCopy U p i (right e) = vertexCopy U p j (right f) := by
    simpa using congrArg right h
  have hl' := (vertexCopy_eq_iff U p i j (left e) (left f)).mp hl
  have hr' := (vertexCopy_eq_iff U p i j (right e) (right f)).mp hr
  have hef : e = f := by
    apply Subtype.ext
    exact Prod.ext hl'.1 hr'.1
  have hij : i = j := by
    rcases hcover (edge_adj e) with he | he
    · exact hl'.2.resolve_left (fun hnot => hnot he)
    · exact hr'.2.resolve_left (fun hnot => hnot he)
  exact Prod.ext hij hef

/-- The old vertices, private interiors and occupied apices of `Q`, viewed
as the nonroot set expected by the established rooted-power API. -/
noncomputable abbrev QNonroots (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d : ℕ) :=
  nonroots F c U d (Occupied c U)

/-- The vertex map sends old vertices to the old powered graph, shared
occupied roots to the two target apices, and each tagged private interior
to the interior of the corresponding powered old edge. -/
noncomputable def powerForward (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d p : ℕ) :
    E571RootedPower.Vertex (QNonroots F c U d) p →
      E571UniversalSubdivision.Vertex (E571RootedPower.graph F U p) (powerSide c U p) d Bool
  | .inl ⟨.inl w, hw⟩ =>
      old (.inl ⟨w, by simpa [QNonroots, nonroots] using hw⟩)
  | .inl ⟨.inr (.inl (e,j)), hw⟩ =>
      False.elim (hw (by simp [QNonroots, nonroots]))
  | .inl ⟨.inr (.inr b), _⟩ => apex b.val
  | .inr (i, ⟨.inl w, hw⟩) =>
      old (.inr (i, ⟨w, by simpa [QNonroots, nonroots] using hw⟩))
  | .inr (_, ⟨.inr (.inr b), hw⟩) =>
      False.elim (by simpa [QNonroots, nonroots] using hw)
  | .inr (i, ⟨.inr (.inl (e,j)), _⟩) => mid (edgeLift F c U p i e) j


/-- A normal form for the domain of the desired injection. -/
abbrev PowerNormal (F : SimpleGraph W) (c : W → Bool) (U : Finset W) (d p : ℕ) :=
  E571RootedPower.Vertex U p ⊕ ((Fin p × (Edge F c × Fin d)) ⊕ Occupied c U)

/-- Reassociate the rooted power without changing any vertex identifications. -/
noncomputable def powerNormalize (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d p : ℕ) : E571RootedPower.Vertex (QNonroots F c U d) p → PowerNormal F c U d p
  | .inl ⟨.inl w, hw⟩ => .inl (.inl ⟨w, by simpa [QNonroots, nonroots] using hw⟩)
  | .inl ⟨.inr (.inl (e,j)), hw⟩ => False.elim (hw (by simp [QNonroots, nonroots]))
  | .inl ⟨.inr (.inr b), _⟩ => .inr (.inr b)
  | .inr (i, ⟨.inl w, hw⟩) => .inl (.inr (i, ⟨w, by simpa [QNonroots, nonroots] using hw⟩))
  | .inr (_, ⟨.inr (.inr b), hw⟩) => False.elim (by simpa [QNonroots, nonroots] using hw)
  | .inr (i, ⟨.inr (.inl (e,j)), _⟩) => .inr (.inl (i,(e,j)))

noncomputable def powerDenormalize (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d p : ℕ) : PowerNormal F c U d p → E571RootedPower.Vertex (QNonroots F c U d) p
  | .inl (.inl ⟨w,hw⟩) => .inl ⟨old w, by simpa [QNonroots, nonroots, old] using hw⟩
  | .inl (.inr (i,⟨w,hw⟩)) => .inr (i,⟨old w, by simpa [QNonroots, nonroots, old] using hw⟩)
  | .inr (.inl (i,(e,j))) => .inr (i,⟨mid e j, by simp [QNonroots, nonroots, mid]⟩)
  | .inr (.inr b) => .inl ⟨apex b, by simp [QNonroots, nonroots, apex]⟩

@[simp] theorem powerDenormalize_normalize (F : SimpleGraph W) (c : W → Bool)
    (U : Finset W) (d p : ℕ) (x : E571RootedPower.Vertex (QNonroots F c U d) p) :
    powerDenormalize F c U d p (powerNormalize F c U d p x) = x := by
  cases x with
  | inl x =>
    rcases x with ⟨x,hx⟩
    cases x with
    | inl w => rfl
    | inr x =>
      cases x with
      | inl z => exact False.elim (hx (by simp [QNonroots, nonroots]))
      | inr b => rfl
  | inr x =>
    rcases x with ⟨i,⟨x,hx⟩⟩
    cases x with
    | inl w => rfl
    | inr x =>
      cases x with
      | inl z => rcases z with ⟨e,j⟩; rfl
      | inr b => exact False.elim (by simpa [QNonroots, nonroots] using hx)

/-- Embed normal forms into the target vertex type. -/
noncomputable def normalizedForward (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d p : ℕ) : PowerNormal F c U d p →
      E571UniversalSubdivision.Vertex (E571RootedPower.graph F U p) (powerSide c U p) d Bool
  | .inl v => old v
  | .inr (.inl (i,(e,j))) => mid (edgeLift F c U p i e) j
  | .inr (.inr b) => apex b.val

theorem normalizedForward_injective (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d p : ℕ) (hcover : RootCover F U) :
    Function.Injective (normalizedForward F c U d p) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      apply congrArg Sum.inl
      simpa [normalizedForward, old] using h
    | inr y =>
      cases y with
      | inl y => rcases y with ⟨i,e,j⟩; simp [normalizedForward, old, mid] at h
      | inr y => simp [normalizedForward, old, apex] at h
  | inr x =>
    cases x with
    | inl x =>
      rcases x with ⟨i,e,j⟩
      cases y with
      | inl y => simp [normalizedForward, old, mid] at h
      | inr y =>
        cases y with
        | inl y =>
          rcases y with ⟨i',e',j'⟩
          simp only [normalizedForward, mid, Sum.inr.injEq, Sum.inl.injEq,
            Prod.mk.injEq] at h
          have hh : (i,e) = (i',e') := (edgeLift_injective F c U p hcover) h.1
          have hi : i = i' := congrArg Prod.fst hh
          have he : e = e' := congrArg Prod.snd hh
          have hj : j = j' := h.2
          subst i'; subst e'; subst j'
          rfl
        | inr y => simp [normalizedForward, mid, apex] at h
    | inr x =>
      cases y with
      | inl y => simp [normalizedForward, old, apex] at h
      | inr y =>
        cases y with
        | inl y => rcases y with ⟨i,e,j⟩; simp [normalizedForward, mid, apex] at h
        | inr y =>
          simp only [normalizedForward, apex, Sum.inr.injEq] at h
          have hxy : x = y := Subtype.ext h
          rw [hxy]

@[simp] theorem powerForward_eq_normalized (F : SimpleGraph W) (c : W → Bool)
    (U : Finset W) (d p : ℕ) (x : E571RootedPower.Vertex (QNonroots F c U d) p) :
    powerForward F c U d p x = normalizedForward F c U d p (powerNormalize F c U d p x) := by
  cases x with
  | inl x =>
    rcases x with ⟨x,hx⟩
    cases x with
    | inl w => rfl
    | inr x =>
      cases x with
      | inl z => exact False.elim (hx (by simp [QNonroots, nonroots]))
      | inr b => rfl
  | inr x =>
    rcases x with ⟨i,⟨x,hx⟩⟩
    cases x with
    | inl w => rfl
    | inr x =>
      cases x with
      | inl z => rcases z with ⟨e,j⟩; rfl
      | inr b => exact False.elim (by simpa [QNonroots, nonroots] using hx)

/-- The promised vertex map is genuinely injective, including `p=0`. -/
theorem powerForward_injective (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d p : ℕ) (hcover : RootCover F U) : Function.Injective (powerForward F c U d p) := by
  intro x y h
  have hn : powerNormalize F c U d p x = powerNormalize F c U d p y := by
    apply normalizedForward_injective F c U d p hcover
    simpa only [← powerForward_eq_normalized] using h
  have := congrArg (powerDenormalize F c U d p) hn
  simpa only [powerDenormalize_normalize] using this


@[simp] theorem powerForward_copy_old (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d p : ℕ) (i : Fin p) (w : W) :
    powerForward F c U d p (vertexCopy (QNonroots F c U d) p i (old w)) =
      old (vertexCopy U p i w) := by
  by_cases hw : w ∈ U
  · have hw' : old (F := F) (c := c) (d := d) (A := Occupied c U) w ∈
        QNonroots F c U d := (old_mem_nonroots F c U d _ w).mpr hw
    rw [vertexCopy_nonroot _ _ _ _ hw', vertexCopy_nonroot U p i w hw]
    rfl
  · have hw' : old (F := F) (c := c) (d := d) (A := Occupied c U) w ∉
        QNonroots F c U d := by simpa using hw
    rw [vertexCopy_root _ _ _ _ hw', vertexCopy_root U p i w hw]
    rfl

@[simp] theorem powerForward_copy_mid (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d p : ℕ) (i : Fin p) (e : Edge F c) (j : Fin d) :
    powerForward F c U d p (vertexCopy (QNonroots F c U d) p i (mid e j)) =
      mid (edgeLift F c U p i e) j := by
  rw [vertexCopy_nonroot _ _ _ _ (mid_mem_nonroots F c U d (Occupied c U) e j)]
  rfl

@[simp] theorem powerForward_copy_apex (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d p : ℕ) (i : Fin p) (b : Occupied c U) :
    powerForward F c U d p (vertexCopy (QNonroots F c U d) p i (apex b)) = apex b.val := by
  rw [vertexCopy_root _ _ _ _ (apex_not_mem_nonroots F c U d (Occupied c U) b)]
  rfl

/-- The path position of every petal commutes with the vertex map: no path
is reversed, since the edge orientation comes from the inherited colouring. -/
@[simp] theorem powerForward_copy_pathAt (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d p : ℕ) (i : Fin p) (e : Edge F c) (j : Fin (d+2)) :
    powerForward F c U d p (vertexCopy (QNonroots F c U d) p i (pathAt e j)) =
      pathAt (edgeLift F c U p i e) j := by
  unfold pathAt
  split_ifs with h0 hl
  · rw [powerForward_copy_old, edgeLift_left]
  · rw [powerForward_copy_old, edgeLift_right]
  · exact powerForward_copy_mid F c U d p i e _

/-- The actual injective non-induced graph copy from formula (2) in the
note.  It holds for every `p`, including zero, and every `d ≥ 0`
(corresponding to path length `d+1 ≥ 1`).  It uses only independence of
old roots; it does not assume any upper bound or transfer theorem. -/
noncomputable def QPowerCopyJPower (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d p : ℕ) (hcover : RootCover F U) :
    (E571RootedPower.graph (Q F c U d) (QNonroots F c U d) p).Copy
      (J (E571RootedPower.graph F U p) (powerSide c U p) d) := by
  refine ⟨⟨powerForward F c U d p, ?_⟩, powerForward_injective F c U d p hcover⟩
  rintro x y ⟨i,a,b,hab,rfl,rfl⟩
  change (J (E571RootedPower.graph F U p) (powerSide c U p) d).Adj
    (powerForward F c U d p (vertexCopy (QNonroots F c U d) p i a))
    (powerForward F c U d p (vertexCopy (QNonroots F c U d) p i b))
  obtain ⟨z,hz⟩ := (graph_adj_iff (occupiedApex c U) a b).mp hab
  cases z with
  | inl z =>
    rcases z with ⟨e,j⟩
    change s(pathAt e (Fin.castSucc j), pathAt e (Fin.succ j)) = s(a,b) at hz
    rw [Sym2.eq_iff] at hz
    have he : (J (E571RootedPower.graph F U p) (powerSide c U p) d).Adj
        (pathAt (edgeLift F c U p i e) (Fin.castSucc j))
        (pathAt (edgeLift F c U p i e) (Fin.succ j)) :=
      adjacent_segment (fun v : ↥(univ : Finset (E571RootedPower.Vertex U p)) =>
        powerSide c U p v.val) (edgeLift F c U p i e) j
    rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa only [powerForward_copy_pathAt] using he
    · simpa only [powerForward_copy_pathAt] using he.symm
  | inr u =>
    change s(old u.val, apex (occupiedApex c U u)) = s(a,b) at hz
    rw [Sym2.eq_iff] at hz
    let v : ↥(univ : Finset (E571RootedPower.Vertex U p)) := ⟨vertexCopy U p i u.val, mem_univ _⟩
    have he : (J (E571RootedPower.graph F U p) (powerSide c U p) d).Adj
        (old (vertexCopy U p i u.val)) (apex (c u.val)) := by
      have he' := adjacent_apex (F := E571RootedPower.graph F U p) (c := powerSide c U p)
        (d := d) (fun v : ↥(univ : Finset (E571RootedPower.Vertex U p)) =>
          powerSide c U p v.val) v
      change (J (E571RootedPower.graph F U p) (powerSide c U p) d).Adj
        (old (vertexCopy U p i u.val)) (apex (powerSide c U p (vertexCopy U p i u.val))) at he'
      rw [powerSide_copy] at he'
      exact he'
    rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa only [powerForward_copy_old, powerForward_copy_apex, occupiedApex] using he
    · simpa only [powerForward_copy_old, powerForward_copy_apex, occupiedApex] using he.symm

/-- Extremal-number monotonicity in the correct direction.  This is only a
consequence of actual graph containment, not the proposed analytic transfer. -/
theorem QPower_extremal_le_JPower (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (d p n : ℕ) (hcover : RootCover F U) :
    SimpleGraph.extremalNumber n (E571RootedPower.graph (Q F c U d) (QNonroots F c U d) p) ≤
      SimpleGraph.extremalNumber n (J (E571RootedPower.graph F U p) (powerSide c U p) d) :=
  (show (E571RootedPower.graph (Q F c U d) (QNonroots F c U d) p).IsContained
      (J (E571RootedPower.graph F U p) (powerSide c U p) d) from
    ⟨QPowerCopyJPower F c U d p hcover⟩).extremalNumber_le

end E571UniversalSubdivision
