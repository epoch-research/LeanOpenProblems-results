import Submission.Proof.PlaceOrderAverage
import Submission.Proof.PlaceOrderProbe
import Submission.Proof.PlaceOrderReadout
/-! # Orienting old sites on a common physical middle star -/
namespace PlaceOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open SecantZoom Finset Audit104.Height.Valuation
open scoped Classical
variable {K L Γ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ] {T : Table}

def Strict {T : Table} (B : Bars (K:=K) T) (C : Clock K) := ∀ h∈T.sites, B.order C h 0 < B.order C h 1 ∧ B.order C h 1 < B.order C h 2

theorem Strict.level {B : Bars (K:=K) T} {C : Clock K} (H : Strict B C) {S} (hs : S⊆T.sites) {r} (eq : ∀ h∈S, B.order C h 1=r) : Level (B.cut S hs) C false r :=
  ⟨fun h hh => (eq h hh) ▸ (H h (hs hh)).1,eq,fun h hh => (eq h hh) ▸ (H h (hs hh)).2,by simp⟩

def pivotTag (T : Table) (c : ℂ → ℤ) (m : ℂ) := preferred (star T m) c

def EqualTag (T : Table) (c μ x y : ℂ → ℤ) (h : ℂ) := c h=μ (T.w h 1) ∧ x (T.w h 2)=y (T.w h 0)+2*c h
def SplitTag (T : Table) (c x y : ℂ → ℤ) (h : ℂ) := x (T.w h 2)=c h ∧ y (T.w h 0)= -c h

/-- A common pair/branch with a positive-density load; the comparison stars
and the test site are **not** data supplied by the caller. -/
theorem strict_experiment (B : Bars (K:=K) T) (C : Clock K) (H : Strict B C) {ε : ℝ} (he : 0<ε) (big : 128≤ε*size T) (dense : ε*(size T)^2 ≤ mass T) :
    let c h := B.order C h 1
    let φ := algebraMap K (AlgebraicClosure K)
    let Z := B.map φ
    ∃ (V : ValuationSubring (AlgebraicClosure K)) (D : Gauge (AlgebraicClosure K) V.ValueGroup),
    (∀ x : K, x≠0 → D.At (C.ord x) (φ x)) ∧
    ∃ p∈T.pins, ∃ q∈T.pins, ∃ o∈probeList (Z.pin p) (Z.pin q),
      ε^3/32000000*(size T)^2 ≤ (tested T (fun o h => EqualTag T c (pivotTag T c) (X D o ∘ Z.pin) (Y D o ∘ Z.pin) h ∨ SplitTag T c (X D o ∘ Z.pin) (Y D o ∘ Z.pin) h) o).card := by
  let φ := algebraMap K (AlgebraicClosure K); let Z := B.map φ
  obtain ⟨V,D,faith⟩ := prolong C φ
  refine ⟨V,D,faith,?_⟩
  let c h := B.order C h 1; let d h g := C.ord ((B.site h).1-(B.site g).1)
  let key p q := probeList (Z.pin p) (Z.pin q)
  let test o h := EqualTag T c (pivotTag T c) (X D o ∘ Z.pin) (Y D o ∘ Z.pin) h ∨ SplitTag T c (X D o ∘ Z.pin) (Y D o ∘ Z.pin) h
  refine shared_probe (c:=c) (menu:=key) (test:=test) (fun p q => probeList_card ..) ?_ he big dense
  have ps (f) (hf : f∈T.sites) i : D.At (B.order C f i) ((Z.site f).1-(Z.pin (T.w f i)).1) := by
    simpa [Z,Bars.map,mapPt,Bars.order,map_sub] using faith _ (B.bar f hf i).xn
  have ds (f) (hf : f∈T.sites) (g) (hg : g∈T.sites) (ne : f≠g) : D.At (d f g) ((Z.site f).1-(Z.site g).1) := by
    simpa [Z,Bars.map,mapPt,d,map_sub] using faith _ (sub_ne_zero.mpr (B.sx.ne hf hg ne))
  have dc (f g) : d f g=d g f := by dsimp only [d,Clock.ord]; rw [← ord_neg,neg_sub]
  intro m F hF G hG K' hK el
  let S := star T m; let μ := preferred S c
  have st {a} (ha : a∈S) : a∈T.sites := (mem_filter.mp ha).1
  have md {a} (ha : a∈S) : T.w a 1=m := (mem_filter.mp ha).2
  have midBar {a} (ha : a∈S) : Bar (Z.site a) (Z.pin m) := md ha ▸ Z.bar a (st ha) 1
  have midAt {a} (ha : a∈S) : D.At (c a) ((Z.site a).1-(Z.pin m).1) := md ha ▸ ps a (st ha) 1
  have distinct {f g} (hf : f∈S) (hg : g∈S) (dd : B.order C g 0<d f g) (ab : B.order C g 0<B.order C f 2) : (Z.pin (T.w g 0)).2 ≠ (Z.pin (T.w f 2)).2 := by
    intro eq; have ep := Z.py (T.pin_mem g (st hg) 0) (T.pin_mem f (st hf) 2) eq
    have v := ps g (st hg) 0
    by_cases fg : f=g
    · exact (T.distinct f (st hf)).ne (by decide : (0:Fin 3)≠2) (fg ▸ ep)
    · have e := v.changeLeft ((ds f (st hf) g (st hg) fg).deep dd); rw [ep] at e; exact ab.ne (e.unique (ps f (st hf) 2))
  let Good (a b d' : ℂ) := ∃ o∈key (T.w b 0) (T.w d' 2), test o a
  have equ {f g k : ℂ} (hf : f∈S) (hg : g∈S) (hk : k∈S) (fg : f≠g) (fk : f≠k) (kg : k≠g)
      (ef : c f=μ) (eg : c g=μ) (ek : c k=μ) (same : d f g=d f k) (le : d f g ≤ d k g) : Good f g k := by
    have l := H f (st hf); have ag := (H g (st hg)).1; have bk := (H k (st hk)).2
    change _ < c f ∧ c f < _ at l; change _<c g at ag; change c k<_ at bk
    have cc := D.fork (midAt hf) (midAt hg) (ds f (st hf) g (st hg) fg); rw [ef,eg,min_self] at cc
    obtain ⟨o,hp,hq,tag⟩ := equal_probe (Z.bar f (st hf) 0) (Z.bar f (st hf) 2) (ps f (st hf) 0) (ps f (st hf) 2)
      (midBar hf) (midBar hg) (midBar hk) (ef ▸ midAt hf) (eg ▸ midAt hg) (ek ▸ midAt hk) (Z.bar g (st hg) 0) (Z.bar k (st hk) 2)
      (ps g (st hg) 0) (ps k (st hk) 2) (ds f (st hf) g (st hg) fg) (same ▸ ds f (st hf) k (st hk) fk) (ds k (st hk) g (st hg) kg)
      (by omega) (by omega) (by omega) (by omega) cc le
    refine ⟨o,probeList_mem (distinct hk hg (by omega) (by omega)) hp hq,Or.inl ⟨?_,?_⟩⟩
    · change c f=preferred (star T (T.w f 1)) c; rw [md hf]; exact ef
    · change X _ _ _ = Y _ _ _ + 2*c f; rwa [ef]
  have str {f g k : ℂ} (hf : f∈S) (hg : g∈S) (hk : k∈S) (lo : c g<c f) (hi : c f<c k) : Good f g k := by
    obtain ⟨o,hp,hq,tag⟩ := straddle_probe (Z.bar f (st hf) 0) (Z.bar f (st hf) 2) (ps f (st hf) 0) (ps f (st hf) 2)
      (midBar hf) (midBar hg) (midBar hk) (midAt hf) (midAt hg) (midAt hk) (Z.bar g (st hg) 0) (Z.bar k (st hk) 2) (ps g (st hg) 0) (ps k (st hk) 2)
      (H g (st hg)).1 lo hi (H k (st hk)).2 (H f (st hf)).1 (H f (st hf)).2
    have dp := ((midAt hg).changeRight ((midAt hk).deep (lo.trans hi))).flip
    have dd := dp.unique (ds k (st hk) g (st hg) (fun e => (lo.trans hi).ne (congrArg c e.symm)))
    have a := (H g (st hg)).1; change _<c g at a; have b := (H k (st hk)).2; change c k<_ at b
    exact ⟨o,probeList_mem (distinct hk hg (by omega) (by omega)) hp hq,Or.inr tag⟩
  obtain ⟨fg,fk,gk,eq|dif⟩ := el
  · obtain ⟨ef,eg,ek⟩ := eq; change c F=μ at ef; change c G=μ at eg; change c K'=μ at ek
    have tri (f g k : ℂ) (hf : f∈S) (hg : g∈S) (hk : k∈S) (fg : f≠g) (fk : f≠k) (gk : g≠k) := D.fork (ds f (st hf) k (st hk) fk) (ds g (st hg) k (st hk) gk) (ds f (st hf) g (st hg) fg)
    have t₁ := tri F G K' hF hG hK fg fk gk; have t₂ := tri F K' G hF hK hG fk fg gk.symm; have t₃ := tri G K' F hG hK hF gk fg.symm fk.symm
    have d₁ := dc K' G; have d₂ := dc G F; have d₃ := dc K' F
    by_cases e : d F G=d F K' ∧ d F G≤d K' G
    · exact ⟨F,G,K',rfl,equ hF hG hK fg fk gk.symm ef eg ek e.1 e.2⟩
    by_cases e' : d G F=d G K' ∧ d G F≤d K' F
    · exact ⟨G,F,K',by ext; simp [nodes]; tauto,equ hG hF hK fg.symm gk fk.symm eg ef ek e'.1 e'.2⟩
    exact ⟨K',F,G,by ext; simp [nodes]; tauto,equ hK hF hG fk.symm gk.symm fg.symm ek ef eg (by omega) (by omega)⟩
  · obtain ⟨n₁,n₂,n₃⟩ := dif
    rcases lt_or_gt_of_ne n₁ with a|a <;> rcases lt_or_gt_of_ne n₂ with b|b <;> rcases lt_or_gt_of_ne n₃ with d|d
    all_goals first | omega | exact ⟨F,G,K',rfl,str hF hG hK (by omega) (by omega)⟩ | exact ⟨F,K',G,by ext; simp [nodes]; tauto,str hF hK hG (by omega) (by omega)⟩ | exact ⟨G,F,K',by ext; simp [nodes]; tauto,str hG hF hK (by omega) (by omega)⟩ | exact ⟨G,K',F,by ext; simp [nodes]; tauto,str hG hK hF (by omega) (by omega)⟩ | exact ⟨K',F,G,by ext; simp [nodes]; tauto,str hK hF hG (by omega) (by omega)⟩ | exact ⟨K',G,F,by ext; simp [nodes]; tauto,str hK hG hF (by omega) (by omega)⟩
end
end PlaceOrder
