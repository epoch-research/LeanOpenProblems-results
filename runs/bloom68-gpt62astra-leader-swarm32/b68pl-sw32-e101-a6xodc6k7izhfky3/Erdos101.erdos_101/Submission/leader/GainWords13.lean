import Submission.TestFamily13
import Submission.WordData13


set_option linter.unusedSectionVars false
namespace Erdos101.GainWords13
open FourLift Finset

set_option maxHeartbeats 1000000 in
private theorem roles : ∀ (a b c:Fin 4), a≠b → a≠c → b≠c →
    ∃ σ:Perm, σ 0=a ∧ σ 1=b ∧ σ 2=c := by decide

namespace Word
variable {J κ ρ F:Type*} (w:Word J ρ)

noncomputable def orient (j:J) : Perm := (roles _ _ _ (w.sd j) (w.st j) (w.dt j)).choose
@[simp] theorem first (j:J) : w.orient j 0=w.src j := (roles _ _ _ (w.sd j) (w.st j) (w.dt j)).choose_spec.1
@[simp] theorem second (j:J) : w.orient j 1=w.dst j := (roles _ _ _ (w.sd j) (w.st j) (w.dt j)).choose_spec.2.1
@[simp] theorem third (j:J) : w.orient j 2=w.tag j := (roles _ _ _ (w.sd j) (w.st j) (w.dt j)).choose_spec.2.2

variable (W:Web F κ ρ)
abbrev fromSite (j:J) := W.x (w.host j) (w.src j)
abbrev toSite (j:J) := W.x (w.host j) (w.dst j)
abbrev tagSite (j:J) := W.x (w.host j) (w.tag j)

def Closed (next:Equiv.Perm J) := ∀ j,w.toSite W j=w.fromSite W (next j)

variable [Field F]
def step (p:κ→Fin 3→F) (j:J) : F :=
  (p (w.fromSite W j) 0 - p (w.tagSite W j) 0) / (p (w.toSite W j) 0 - p (w.tagSite W j) 0)

noncomputable def holonomy [Fintype J] (p:κ→Fin 3→F) : F := ∏ j,w.step W p j

variable [DecidableEq κ]


theorem closed_of_positions {V:Type*} [AddCommGroup V] [Module F V] (p:κ→V) (h:Web.Actual (W:=W) p)
    (next:Equiv.Perm J) (same:∀ j,p (w.toSite W j)=p (w.fromSite W (next j))) : w.Closed W next := by
  intro j; by_contra hn
  exact h.apart _ _ hn 1 (by simpa only [one_smul] using same j)


theorem match_coefficients {V:Type*} [AddCommGroup V] [Module F V] (p:κ→V)
    (geom:Web.Actual (W:=W) p) (j:J) {a b:F}
    (model:p (w.fromSite W j)=a • p (w.toSite W j)+b • p (w.tagSite W j)) :
    W.a (w.host j) (w.orient j) = a ∧ W.b (w.host j) (w.orient j) = b := by
  have hi := LinearIndependent.pair_iff' (K:=F) (x:=p (w.toSite W j)) (y:=p (w.tagSite W j)) (geom.nonzero _)
  have li := hi.mpr (fun c=>Ne.symm (geom.apart _ _ ((W.distinct _).ne (w.dt j).symm) c))
  apply li.eq_of_pair
  exact (Eq.trans (by simpa [fromSite,toSite,tagSite] using (geom.models (w.host j) (w.orient j)).symm) model)


theorem affine_gain (p:κ→Fin 3→F) (geom:Web.Actual (W:=W) p) (aff:∀i,p i 2=1)
    (j:J) (sep:p (w.toSite W j) 0≠p (w.tagSite W j) 0) : W.a (w.host j) (w.orient j)=w.step W p j := by
  have h : p (w.fromSite W j)=W.a (w.host j) (w.orient j) • p (w.toSite W j) +
    W.b (w.host j) (w.orient j) • p (w.tagSite W j) := by simpa [fromSite,toSite,tagSite] using geom.models (w.host j) (w.orient j)
  let a := W.a (w.host j) (w.orient j)
  let b := W.b (w.host j) (w.orient j)
  have hsum : 1=a+b := by simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,aff,mul_one,a,b] using congrFun h 2
  have hx : p (w.fromSite W j) 0=a*p (w.toSite W j) 0+b*p (w.tagSite W j) 0 := congrFun h 0
  apply (eq_div_iff (sub_ne_zero.mpr sep)).mpr
  change a*(p (w.toSite W j) 0-p (w.tagSite W j) 0)=_
  calc
    _ = a*p (w.toSite W j) 0+b*p (w.tagSite W j) 0-(a+b)*p (w.tagSite W j) 0 := by ring
    _ = _ := by rw [←hx,←hsum,one_mul]

end Word
end Erdos101.GainWords13

namespace Erdos101.GainWords13
open FourLift CurveChange13 Finset
variable {J ρ κ E F:Type*} [Field E] [Field F] [Fintype J]


theorem telescope (next:Equiv.Perm J) (u v:J→κ) (s:κ→Fˣ) (g:J→F) (closed:∀i,v i=u (next i)) :
    (∏i,(s (u i):F)*g i*↑(s (v i))⁻¹)=∏i,g i := by
  have h : (∏i,(s (v i):F))=∏i,(s (u i):F) := by
    simp_rw [closed]; exact Equiv.prod_comp next (fun i=>(s (u i):F))
  simp only [prod_mul_distrib,Units.val_inv_eq_inv_val,prod_inv_distrib,h]
  have hn : (∏i,(s (u i):F))≠0 := prod_ne_zero_iff.mpr (fun i _=>(s (u i)).ne_zero)
  field_simp

variable [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ] {W:Web E κ ρ}
  [CharZero E] {ι:E→+*ℝ} (T:Test ι)


theorem clean_word {k:ℕ} (C:(mapWeb T.φ W).Core k) (s:C.V→T.Fˣ) (P:Finset ρ)
    (good:∀ r:C.Rows, (r.1:ρ)∉P → ∃a:T.k, algebraMap T.k T.F a=(C.H.twist s).a r)
    (p:κ→Fin 3→E) (geom:Web.Actual (W:=W) p) (aff:∀x,p x 2=1) (w:Word J ρ) (next:Equiv.Perm J)
    (link:w.Closed W next) (sep:∀i,p (w.toSite W i) 0 ≠ p (w.tagSite W i) 0)
    (kept:∀i,w.host i∈C.E\P) : IsAlgebraic ℚ (w.holonomy W p) := by
  let row (i:J) : C.Rows := (⟨w.host i,(mem_sdiff.mp (kept i)).1⟩,w.orient i)
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice (fun i=>good (row i) (mem_sdiff.mp (kept i)).2)
  have href (i:J) : algebraMap T.k T.F (c i) = (s (C.H.u (row i)):T.F) * T.φ (w.step W p i) * ↑(s (C.H.v (row i)))⁻¹ := by
    rw [hc]
    change _ * T.φ (W.a (w.host i) (w.orient i)) * _ = _
    rw [w.affine_gain W p geom aff i (sep i)]
  have link' (i:J) : C.H.v (row i)=C.H.u (row (next i)) := by
    apply Subtype.ext
    change W.x _ (w.orient i 1)=W.x _ (w.orient (next i) 0)
    simpa only [Word.second,Word.first] using link i
  have heq : algebraMap T.k T.F (∏ i,c i)=T.φ (w.holonomy W p) := by
    rw [Word.holonomy,map_prod,map_prod]
    calc
      _=(∏i,(s (C.H.u (row i)):T.F) * T.φ (w.step W p i) * ↑(s (C.H.v (row i)))⁻¹) := Finset.prod_congr rfl (fun i _=>href i)
      _=_ := telescope next _ _ s _ link'
  by_contra h
  exact T.nonconstant _ h (heq ▸ isAlgebraic_algebraMap (A:=T.F) (∏i,c i))

end Erdos101.GainWords13

namespace Erdos101.LiftData12.Stages
open CurveChange13
variable {E L:Type*} [Field E] [CharZero E] {ι:E→+*ℝ} {p:L→Fin 3→E}
  {κ ρ:ℕ→Type*} [∀ n,Fintype (κ n)] [∀ n,Fintype (ρ n)] [∀ n,DecidableEq (κ n)] [∀ n,DecidableEq (ρ n)]
  {D:LiftData12 p κ ρ} {T:Test ι} (R:D.Stages T)


def SparseAt (L j:ℕ) : Prop :=
  ∃ (s:(R.core j).V→T.Fˣ) (P:Finset (ρ (R.t j))), L*P.card≤(R.core j).V.card^2 ∧
  ∀ i:(R.core j).Rows, (i.1:ρ (R.t j))∉P → ∃ a b:T.k, algebraMap T.k T.F a=((R.core j).H.twist s).a i ∧
    algebraMap T.k T.F b=((R.core j).H.twist s).b i

@[simp] theorem sparseAt_rate (j:ℕ) : R.SparseAt (rate (D:=D)) j ↔ R.Sparse j := Iff.rfl

theorem sparseAt_mono {A B j:ℕ} (h:B≤A) (hs:R.SparseAt A j) : R.SparseAt B j := by
  obtain ⟨s,P,hP,hg⟩ := hs
  exact ⟨s,P,(Nat.mul_le_mul_right _ h).trans hP,hg⟩

end Erdos101.LiftData12.Stages

namespace Erdos101.GainWords13.Motifs
open FourLift CurveChange13 LiftData12 Filter Finset
open scoped Classical
variable {E L J:Type*} [Field E] [CharZero E] {ι:E→+*ℝ} {p:L→Fin 3→E} [Fintype J]
  {κ ρ Z:ℕ→Type*} [∀ n,Fintype (κ n)] [∀ n,Fintype (ρ n)] [∀ n,Fintype (Z n)]
  [∀ n,DecidableEq (κ n)] [∀ n,DecidableEq (ρ n)]
  {D:LiftData12 p κ ρ} {T:Test ι} (A:Motifs D J Z)


theorem charge {n k:ℕ} (C:(D.testedWeb T n).Core k) (P:Finset (ρ n)) (s:C.V→T.Fˣ)
    (good:∀r:C.Rows,(r.1:ρ n)∉P→∃a:T.k,algebraMap T.k T.F a=(C.H.twist s).a r) :
    Fintype.card (Z n) ≤ C.damage P * A.m := by
  let bad := univ \ (C.E\P)
  let use (z:Z n) (e:ρ n) := ∃i:J, (A.path n z).host i=e
  have must (z:Z n) : ∃e∈bad,use z e := by
    by_contra! hn
    apply (A.trans n z)
    apply clean_word T C s P good _ (D.actual n) (fun x=>D.affine _) (A.path n z) A.next (A.closed n z) (A.sep n z)
    intro i
    by_contra h
    exact hn _ (mem_sdiff.mpr ⟨mem_univ _,h⟩) ⟨i,rfl⟩
  have h : (univ:Finset (Z n)).card*1 ≤ bad.card*A.m := by
    apply card_mul_le_card_mul use
    · intro z _; obtain ⟨e,he,hu⟩ := must z
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hu⟩⟩
    · intro e _
      convert A.congestion n e using 1
      congr 1
      ext z; simp [Finset.bipartiteBelow,use]
  simpa [Web.Core.damage,bad] using h


noncomputable def rounds := ⌈1/A.c⌉₊+1
noncomputable def obstructionRate := 4*A.rounds*(A.m+1)

theorem rounds_pos : 0<A.rounds := Nat.succ_pos _

theorem cover_square (n:ℕ) : (Fintype.card (κ n))^2≤A.rounds*Fintype.card (Z n) := by
  have h : (1:ℝ)≤(A.rounds:ℝ)*A.c := (div_le_iff₀ A.positive).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))
  have e : (Fintype.card (κ n):ℝ)^2≤(A.rounds:ℝ)*(Fintype.card (Z n):ℝ) := calc
    _=1*(Fintype.card (κ n):ℝ)^2 := by rw [one_mul]
    _≤((A.rounds:ℝ)*A.c)*(Fintype.card (κ n):ℝ)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _≤_ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (A.density n) (Nat.cast_nonneg _)
  exact_mod_cast e


theorem blocked [Nonempty L] (R:D.Stages T) : ∀ᶠ j in atTop, ¬ R.SparseAt A.obstructionRate j := by
  filter_upwards [eventually_ge_atTop A.obstructionRate,R.size_tends.eventually_ge_atTop 1] with j hj hs
  rintro ⟨s,P,hP,hc⟩
  let i := R.t j
  let n := Fintype.card (κ i)
  let k := D.level i
  let C := R.core j
  let lost := (univ\C.E).card
  let β := A.obstructionRate
  have kpos : 0<k := (show 0 < i+2 by omega).trans_le (D.growth _)
  obtain ⟨x,hx⟩ := card_pos.mp hs
  have hn : 0<n := Fintype.card_pos_iff.mpr ⟨x⟩
  have k_le : k≤n := (by omega : k≤3*k).trans ((D.degree_all i x).trans ((D.original i).maxdegree univ x))
  have top : β*P.card ≤ n^2 := hP.trans <| Nat.pow_le_pow_left (Finset.card_le_univ _) _
  have low : β*lost ≤ n^2 := by
    have kp : 0<(k:ℝ) := by exact_mod_cast kpos
    have he : (lost:ℝ)/(k:ℝ)^2 ≤ ((j:ℝ)+1)⁻¹ := R.loss j
    have H := (div_le_iff₀ (show (0:ℝ)<(k:ℝ)^2 by positivity)).mp he
    have hpos : (0:ℝ)<j+1 := by positivity
    have HH : ((j:ℝ)+1)*(lost:ℝ) ≤ (k:ℝ)^2 := by
      calc
        _ ≤ ((j:ℝ)+1)*(((j:ℝ)+1)⁻¹*(k:ℝ)^2) := mul_le_mul_of_nonneg_left H hpos.le
        _=_ := by rw [←mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]
    have hh : (j+1)*lost ≤ k^2 := by exact_mod_cast HH
    exact ((Nat.mul_le_mul_right _ (hj.trans (Nat.le_succ _))).trans hh).trans (Nat.pow_le_pow_left k_le _)
  have charge' := A.charge C P s (fun r hr=>by obtain ⟨a,b,ha,_⟩ := hc r hr; exact ⟨a,ha⟩)
  have fin : C.damage P ≤ lost+P.card := by
    apply (Finset.card_le_card (t:=(univ\C.E)∪P) ?_).trans (Finset.card_union_le ..)
    intro e he; change e∈univ\(C.E\P) at he
    by_cases hp:e∈P
    · exact mem_union_right _ hp
    · exact mem_union_left _ <| mem_sdiff.mpr ⟨mem_univ _,fun h=>(mem_sdiff.mp he).2 (mem_sdiff.mpr ⟨h,hp⟩)⟩
  have H : 4*n^2 ≤ 2*n^2 := calc
    _ ≤ 4*(A.rounds*Fintype.card (Z i)) := Nat.mul_le_mul_left _ (A.cover_square i)
    _ ≤ 4*(A.rounds*((lost+P.card)*A.m)) := by
      gcongr; exact charge'.trans (Nat.mul_le_mul_right _ fin)
    _ ≤ 4*(A.rounds*((lost+P.card)*(A.m+1))) := by gcongr; omega
    _ = β*lost + β*P.card := by dsimp [β,obstructionRate]; ring
    _ ≤ n^2+n^2 := Nat.add_le_add low top
    _ = _ := by ring
  have hp : 0<n^2 := by positivity
  omega

end Erdos101.GainWords13.Motifs

namespace Erdos101.GainWords13.Motifs
open CurveChange13 Filter
variable {E L J:Type*} [Field E] [CharZero E] {ι:E→+*ℝ} {p:L→Fin 3→E} [Fintype J]
  {κ ρ Z:ℕ→Type*} [∀ n,Fintype (κ n)] [∀ n,Fintype (ρ n)] [∀ n,Fintype (Z n)]
  [∀ n,DecidableEq (κ n)] [∀ n,DecidableEq (ρ n)]
  {D:LiftData12 p κ ρ} {T:Test ι} (A:Motifs D J Z)

theorem obstructionRate_pos : 0<A.obstructionRate := by
  have := A.rounds_pos
  dsimp [obstructionRate]; positivity


theorem forbidden [Nonempty L] (R:D.Stages T) (often:∃ᶠ j in atTop,R.SparseAt A.obstructionRate j) : False :=
  often (A.blocked R)

include A in

theorem forbidden_of_all [Nonempty L] [Algebra.EssFiniteType ℚ E] (e:E→+*ℝ)
    (upper:∀ (T:Test e) (R:D.Stages T) (M:ℕ),0<M→∃ᶠ j in atTop,R.SparseAt M j) : False := by
  obtain ⟨T,⟨R⟩⟩ := D.models_exist e
  exact A.forbidden R (upper T R _ A.obstructionRate_pos)

end Erdos101.GainWords13.Motifs







