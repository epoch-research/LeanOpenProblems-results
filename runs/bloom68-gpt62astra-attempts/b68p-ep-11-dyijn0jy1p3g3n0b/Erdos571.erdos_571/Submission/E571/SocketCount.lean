import Submission.E571.SocketScaffold
import Submission.E571.SocketRectangle

/-! Finite, normalized socket-rectangle counts for arbitrary predicates on the
old scaffold. `box_mass` counts with repetitions. It does not depend on any
of the ampleness hypotheses. -/
noncomputable section
open SimpleGraph Function Finset Filter
open scoped Classical Topology BigOperators
namespace Erdos571.Upper.SocketScaffold
open SocketWedge SocketRectangle
variable {K : Kernel} {X : Type*} [Finite X] {S : SimpleGraph X} {p : K.A → X} (T : SocketScaffold K S p)

/-- Test all pairs of a labelled rectangle, before discarding coincidences. -/
def allPairs {V : Type*} (Q : (X → V) → Prop) (s m : ℕ) (f : T.Grid s m → V) :=
  ∀ a b, Q (f ∘ T.pickPos s m a b)

section FiniteCount
variable {V : Type*} {G : SimpleGraph V}

private def plug {v : V} (r : Row T.rowGraph T.pin G v) (c : Column G v) (x : X) : V :=
  if h : x = p K.tip0 then c.val else r.val ⟨x,h⟩

private theorem plug_fill {s m : ℕ} (v : V) (r : Fin s → Row T.rowGraph T.pin G v)
    (c : Fin m → Column G v) (a : Fin s) (b : Fin m) :
    (fill v r c : T.Grid s m → V) ∘ T.pickPos s m a b = T.plug (r a) (c b) := by
  funext x; by_cases hx : x = p K.tip0
  · subst x; simp [plug,column,comp_apply]
  · simp [comp_apply, plug,pickPos,hx, rowNode]

variable [Finite V]

private theorem pairs_ge (Q : (X → V) → Prop) : Nat.card {f : S →g G // Q f} ≤
    Nat.card (Pair (Row T.rowGraph T.pin G) (fun v => ↥(Column G v)) (fun _ r c => Q (T.plug r c))) := by
  let r (f : S →g G) : Row T.rowGraph T.pin G (f T.socket0) := ⟨⟨fun x => f x.val, fun h => f.map_adj h⟩,rfl⟩
  let c (f : S →g G) : Column G (f T.socket0) := ⟨f (p K.tip0), f.map_adj ((T.leaf0 _).mpr rfl).symm⟩
  have recover (f : S →g G) : T.plug (r f) (c f) = f := by
    funext x; by_cases hx : x = p K.tip0 <;> simp [plug,r,c,hx]
  let pair : {f : S →g G // Q f} → Pair (Row T.rowGraph T.pin G) (fun v => ↥(Column G v)) (fun _ r c => Q (T.plug r c)) :=
    fun ⟨f,hf⟩ => ⟨⟨_,r f⟩,⟨c f,(congrArg Q (recover f)).mpr hf⟩⟩
  apply Nat.card_le_card_of_injective pair
  intro f g he
  have h := congrArg (fun z : Pair (Row T.rowGraph T.pin G) (fun v => ↥(Column G v)) (fun _ r c => Q (T.plug r c)) => T.plug z.1.2 z.2.val) he
  exact Subtype.ext (RelHom.ext fun x => congrFun ((recover f.val).symm.trans (h.trans (recover g.val))) x)

private def boxEquiv {Y : Type*} (R C : Y → Type*) (P : (v : Y) → R v → C v → Prop) (s m : ℕ) :
    Box R C P s m ≃ {z : (v : Y) × (Fin s → R v) × (Fin m → C v) // ∀ i j, P z.1 (z.2.1 i) (z.2.2 j)} where
  toFun := fun ⟨⟨v,c⟩,r⟩ => ⟨⟨v,fun i => (r i).val,c⟩,fun i => (r i).prop⟩
  invFun := fun ⟨⟨v,r,c⟩,h⟩ => ⟨⟨v,c⟩,fun i => ⟨r i,h i⟩⟩
  left_inv := fun ⟨⟨_,_⟩,_⟩ => rfl
  right_inv := fun ⟨⟨_,_,_⟩,_⟩ => rfl

omit [Finite V] in
private theorem box_eq (Q : (X → V) → Prop) (s m : ℕ) :
    Nat.card (Box (Row T.rowGraph T.pin G) (fun v => ↥(Column G v)) (fun _ r c => Q (T.plug r c)) s m) =
    Nat.card {f : T.grid s m →g G // T.allPairs Q s m f} := by
  apply Nat.card_congr
  refine (boxEquiv (Row T.rowGraph T.pin G) (fun v => ↥(Column G v)) (fun _ r c => Q (T.plug r c)) s m).trans (Equiv.subtypeEquiv equivHom ?_)
  rintro ⟨v,r,c⟩
  change (∀ i j, Q (T.plug (r i) (c j))) ↔ ∀ i j, Q ((fill v r c : T.Grid s m → V) ∘ T.pickPos s m i j)
  simp_rw [T.plug_fill]

/-- Count inequality at a finite host of maximum neighbor count `D`. Only an
upper bound on the fiber sizes is used in passing to the two powers. -/
theorem box_card (Q : (X → V) → Prop) {s m : ℕ} (hs : 0 < s) (hm : 0 < m) {D : ℕ}
    (deg : ∀ v : V, Nat.card (G.neighborSet v) ≤ D) :
    Nat.card {f : S →g G // Q f}^(m*s) ≤
      ((Nat.card V * D^(Nat.card T.RowV - 1))^(m-1))^s * (Nat.card V * D^m)^(s-1) *
        Nat.card {f : T.grid s m →g G // T.allPairs Q s m f} := by
  have h := rectangle (Row T.rowGraph T.pin G) (fun v => ↥(Column G v)) (fun _ r c => Q (T.plug r c)) hs hm le_rfl
    (fun v => (TreeCount.rooted_bounds T.row_isTree T.pin v (fun u => ⟨Nat.zero_le _,deg u⟩)).2) deg
  rw [T.box_eq] at h
  exact (Nat.pow_le_pow_left (T.pairs_ge Q) _).trans h
end FiniteCount

private theorem scale_identity (n d C : ℝ) (r : ℕ) {s m : ℕ} (hs : 0 < s) (hm : 0 < m) :
    (((n*(C*d)^r)^(m-1))^s * (n*(C*d)^m)^(s-1)) * (n*d^(s*r+m)) =
      C^(r*(m-1)*s+m*(s-1)) * (n*d^(r+1))^(m*s) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, mul_pow, pow_mul]
  ring

variable {β : ℝ} (H : HostSeq β)

/-- Normalized count version of the rectangle inequality. The constant depends
only on the scaffold, rectangle dimensions, and almost-regularity constant. -/
theorem box_mass (Q : ∀ i, (X → H.V i) → Prop) {s m : ℕ} (hs : 0 < s) (hm : 0 < m) (i : ℕ) :
    H.mass S Q i ^ (m*s) ≤ (H.K : ℝ)^((Nat.card T.RowV - 1)*(m-1)*s + m*(s-1)) *
      H.mass (T.grid s m) (fun j => T.allPairs (Q j) s m) i := by
  let r := Nat.card T.RowV - 1
  have er : Nat.card X - 1 = r+1 := by
    let _ := Fintype.ofFinite X
    have h : Nat.card T.RowV = Nat.card X - 1 := by
      change Nat.card {x : X // ¬x = p K.tip0} = _
      simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    have hpos := Nat.card_pos_iff.mpr ⟨⟨T.pin⟩,inferInstance⟩
    dsimp only [r]; omega
  have ef : Nat.card (T.Grid s m) - 1 = s*r+m := by rw [card_vertex]; dsimp only [r]; omega
  let old := Nat.card {f : S →g H.G i // Q i f}
  let box := Nat.card {f : T.grid s m →g H.G i // T.allPairs (Q i) s m f}
  let coeff := (((H.n i:ℝ)*((H.K:ℝ)*H.d i)^r)^(m-1))^s * ((H.n i:ℝ)*((H.K:ℝ)*H.d i)^m)^(s-1)
  let C := (H.K : ℝ)^(r*(m-1)*s + m*(s-1))
  have hc : (old:ℝ)^(m*s) ≤ coeff * box := by
    have deg (v : H.V i) : Nat.card ((H.G i).neighborSet v) ≤ H.K * H.d i := by
      rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]; exact H.degHi i v
    have hn := T.box_card (Q i) hs hm deg
    rw [Nat.card_fin] at hn
    dsimp only [coeff,old,box,r]; exact_mod_cast hn
  have he : coeff * H.scale (s*r+m) i = C * (H.scale (r+1) i)^(m*s) := scale_identity _ _ _ _ hs hm
  change ((old:ℝ) / H.scale _ i) ^ _ ≤ C * ((box:ℝ) / H.scale _ i)
  rw [er,ef,div_pow,mul_div_assoc',div_le_div_iff₀ (pow_pos (H.scale_pos ..) _) (H.scale_pos ..)]
  calc
    _ ≤ (coeff * box) * H.scale (s*r+m) i := mul_le_mul_of_nonneg_right hc (H.scale_pos ..).le
    _ = _ := by linarith only [congrArg (· * (box:ℝ)) he]

end Erdos571.Upper.SocketScaffold
