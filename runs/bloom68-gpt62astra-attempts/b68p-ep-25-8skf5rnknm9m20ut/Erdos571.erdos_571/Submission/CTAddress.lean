import Submission.CTSubdivision

/-! Addresses of all vertices of a child power in the route for the parent
power. Old roots are shared ports; subdivision vertices have both a copy
index and an old edge index. -/
namespace E571.CT.Template
open SimpleGraph Function
noncomputable section
variable (T : Template) (m t : ℕ)

abbrev edgeName (i : Fin t) (e : T.E) : Fin (T.PowerPattern t).e := Layout.number (i,e)

def addrFn : (T.child m).PV t → CapV (T.PowerPattern t) m
  | .inl (.inl b) => cap b
  | .inl (.inr r) => port ((T.power t).decode.symm (.inl r))
  | .inr (i,.inl u) => port ((T.power t).decode.symm (.inr (i,u)))
  | .inr (i,.inr (e,k)) => mid (T.edgeName t i e) k

def addr : (T.child m).PV t ↪ CapV (T.PowerPattern t) m := ⟨T.addrFn m t, by
  rintro ((b|r)|⟨i,(u|⟨e,k⟩)⟩) ((b'|r')|⟨i',(u'|⟨e',k'⟩)⟩) h <;>
    simp_all [addrFn,edgeName]
  rcases Prod.mk.inj h with ⟨he,rfl⟩
  have hp := Layout.number.injective he
  cases hp; rfl⟩

@[simp] theorem addr_old (i : Fin t) (v : T.V) :
    T.addr m t ((T.child m).slot i (T.old m v)) = port ((T.power t).decode.symm (T.slot i v)) := by
  cases v <;> rfl
@[simp] theorem addr_cap (i : Fin t) (b : Bool) :
    T.addr m t ((T.child m).slot i (T.newCap m b)) = cap b := rfl
@[simp] theorem addr_mid (i : Fin t) (e : T.E) (k : Fin m) :
    T.addr m t ((T.child m).slot i (T.center m e k)) = mid (T.edgeName t i e) k := rfl

private theorem name_left (i : Fin t) (e : T.E) : (T.power t).decode.symm (T.slot i (T.D.left e)) =
    .inl ((T.PowerPattern t).left (T.edgeName t i e)) := by
  apply (T.power t).decode.injective
  rw [Equiv.apply_symm_apply, (T.power t).decode_left (T.edgeName t i e)]
  exact (congrArg (T.power t).left (Layout.number.symm_apply_apply (i,e)) |>.trans (T.power_left i e)).symm
private theorem name_right (i : Fin t) (e : T.E) : (T.power t).decode.symm (T.slot i (T.D.right e)) =
    .inr ((T.PowerPattern t).right (T.edgeName t i e)) := by
  apply (T.power t).decode.injective
  rw [Equiv.apply_symm_apply, (T.power t).decode_right (T.edgeName t i e)]
  exact (congrArg (T.power t).right (Layout.number.symm_apply_apply (i,e)) |>.trans (T.power_right i e)).symm

theorem addr_curve (i : Fin t) (e : T.E) (a : Fin (m+1+1)) :
    T.addr m t ((T.child m).slot i (T.curve m e a)) = track _ m (T.edgeName t i e) a := by
  induction a using Fin.cases with
  | zero => simp only [track,Fin.cases_zero,curve_zero,addr_old,T.name_left]
  | succ a =>
    induction a using Fin.lastCases with
    | last => rw [track,Fin.cases_succ,Fin.lastCases_last,Fin.succ_last,curve_last,addr_old,T.name_right]
    | cast k => simp only [track,Fin.cases_succ,Fin.lastCases_castSucc,curve_inner,addr_mid]

end
end E571.CT.Template
