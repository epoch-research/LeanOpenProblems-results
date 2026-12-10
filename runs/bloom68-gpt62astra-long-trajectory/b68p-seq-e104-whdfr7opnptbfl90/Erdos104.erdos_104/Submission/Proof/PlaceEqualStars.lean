import Submission.Proof.PlaceEqualFrame
import Submission.Proof.PlaceEqualProbe
import Submission.Proof.PlaceOrderAverage

/-! # Orienting actual middle-star triples and sharing a physical pair/branch -/
namespace PlaceEqual
noncomputable section
open SecantZoom PlaceOrder Audit104.Height.Valuation Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K L Γ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ] {T : Table} {C : Clock K} {B : Bars (K:=K) T} {s : K} {t a b : ℂ → ℤ}

abbrev Falling (T : Table) (t : ℂ → ℤ) := ∀ h∈T.sites, t (T.w h 1)<t (T.w h 0)
abbrev Tag (T : Table) (t x y : ℂ → ℤ) (h : ℂ) := y (T.w h 0)=t (T.w h 1)+x (T.w h 2)

theorem routes [IsAlgClosed L] (F : Frame (G C) B s t a b) (U : Signed (G C) B s a) (down : Falling T t)
    (φ : K →+* L) (D : Gauge L Γ) (faith : ∀ x : K, x≠0 → D.At (C.ord x) (φ x)) :
    let Z := B.map φ
    Routes T (fun _ => 0) (fun p q => probeList (Z.pin p) (Z.pin q))
      (fun o => Tag T t (highTag D (φ s) o ∘ Z.pin) (Y D o ∘ Z.pin)) := by
  let Z := B.map φ; let s' := φ s
  have mp {r : ℤ} {x : K} (v : (G C).At r x) : D.At r (φ x) := clock_ord v ▸ faith x v.nz
  have vs {f} (hf : f∈T.sites) : D.At (a f) ((Z.site f).1-s') := by simpa only [Z,s',Bars.map,Function.comp_apply,mapPt,off,map_sub] using mp (F.base _ hf)
  have vq {f} (hf : f∈T.sites) : D.At (a f) ((Z.pin (T.w f 2)).1-s') := by simpa only [Z,s',Bars.map,Function.comp_apply,mapPt,off,map_sub] using mp (F.singleton _ hf)
  have vb {f} (hf : f∈T.sites) : D.At (b f) ((Z.site f).1-(Z.pin (T.w f 2)).1) := by simpa only [Z,Bars.map,Function.comp_apply,mapPt,map_sub] using mp (F.high _ hf)
  have vl {f} (hf : f∈T.sites) {i : Fin 3} (i2 : i≠2) : D.At (t (T.w f i)) ((Z.pin (T.w f i)).1-s') := by simpa only [Z,s',Bars.map,Function.comp_apply,mapPt,off,map_sub] using mp (F.low _ hf i i2).1
  let d f g := C.ord (rz s (B.site f).1-rz s (B.site g).1)
  have vd {f g} (hf : f∈T.sites) (hg : g∈T.sites) (fg:f≠g) : D.At (d f g) (rz s' (Z.site f).1-rz s' (Z.site g).1) := by
    simpa only [d,Z,s',Bars.map,mapPt,Function.comp_apply,rz,rx,map_sub,map_pow,map_inv₀] using faith _ (sub_ne_zero.mpr (U.inj.ne hf hg fg))
  have su {f g} (hf : f∈T.sites) (hg : g∈T.sites) : D.At (min (-a f) (-a g)) (rx s' (Z.site f).1+rx s' (Z.site g).1) := by
    simpa only [Z,s',Bars.map,mapPt,Function.comp_apply,rx,map_sub,map_add,map_inv₀] using mp (U _ hf _ hg)
  have sym f g : d f g=d g f := by dsimp only [d,Clock.ord]; rw [← ord_neg,neg_sub]
  dsimp only; intro m f hf g hg k hk el
  let S := star T m; have st {f} (hf:f∈S) : f∈T.sites := (mem_filter.mp hf).1
  have md {f} (hf:f∈S) : T.w f 1=m := (mem_filter.mp hf).2
  have bar {f} (hf:f∈S) : Bar (Z.site f) (Z.pin m) := md hf ▸ Z.bar f (st hf) 1
  have vm {f} (hf:f∈S) : D.At (t m) ((Z.pin m).1-s') := md hf ▸ vl (st hf) (i:=1) (by decide)
  have less {f} (hf:f∈S) : a f<t m := md hf ▸ (F.low _ (st hf) 1 (by decide)).2
  have more {f} (hf:f∈S) : t m<t (T.w f 0) := md hf ▸ down _ (st hf)
  let key f g k := ∃ o∈probeList (Z.pin (T.w g 0)) (Z.pin (T.w k 2)), Tag T t (highTag D s' o ∘ Z.pin) (Y D o ∘ Z.pin) f
  have good {f g k} (hf:f∈S) (hg:g∈S) (hk:k∈S) (fg:f≠g) (fk:f≠k) (kg:k≠g) (ap : d f g=d f k) (ord : d f g≤d k g) (orient : a g≤a k) : key f g k := by
    obtain ⟨o,root,_,_,_,_,lo,hi⟩ := root_comparison (bar hf) (bar hg) (bar hk) (Z.bar g (st hg) 0) (Z.bar k (st hk) 2) (Z.bar f (st hf) 0) (Z.bar f (st hf) 2)
      (vs (st hf)) (vs (st hg)) (vs (st hk)) (vm hf) (vl (st hg) (by decide : (0:Fin 3)≠2)) (vl (st hf) (by decide : (0:Fin 3)≠2))
      (vb (st hk)) (vb (st hf)) (vq (st hf)) (less hf) orient (less hk) (more hg) (more hf) (F.gap _ (st hk)) (F.gap _ (st hf))
      (vd (st hf) (st hg) fg) (ap ▸ vd (st hf) (st hk) fk) (vd (st hk) (st hg) kg) ord (su (st hf) (st hg)) (su (st hk) (st hg)) (su (st hk) (st hf))
    refine ⟨o,root,?_⟩; change Y D o _ = t (T.w f 1)+highTag D s' o (Z.pin (T.w f 2)); rw [md hf,show highTag D s' o (Z.pin (T.w f 2))=d f g from hi.tag]; exact lo.tag
  let routed f g k := ∃ x y z, nodes (x,y,z)=nodes (f,g,k) ∧ key x y z
  have apex {f g k} (hf:f∈S) (hg:g∈S) (hk:k∈S) (fg:f≠g) (fk:f≠k) (kg:k≠g) (ap : d f g=d f k) (ord : d f g≤d k g) : routed f g k := by
    rcases le_total (a g) (a k) with le|le
    · exact ⟨f,g,k,rfl,good hf hg hk fg fk kg ap ord le⟩
    · exact ⟨f,k,g,by ext; simp [nodes]; tauto,good hf hk hg fk fg kg.symm ap.symm (by rw [← ap,sym g k]; exact ord) le⟩
  have tri {f g k} (hf:f∈S) (hg:g∈S) (hk:k∈S) (fg:f≠g) (fk:f≠k) (gk:g≠k) := D.fork (vd (st hf) (st hk) fk) (vd (st hg) (st hk) gk) (vd (st hf) (st hg) fg)
  obtain ⟨fg,fk,gk,_⟩ := el
  have v₁ := tri hf hg hk fg fk gk; have v₂ := tri hf hk hg fk fg gk.symm; have v₃ := tri hg hk hf gk fg.symm fk.symm
  have d₁ := sym k g; have d₂ := sym g f; have d₃ := sym k f
  change routed f g k
  by_cases e : d f g=d f k ∧ d f g≤d k g
  · exact apex hf hg hk fg fk gk.symm e.1 e.2
  by_cases e' : d g f=d g k ∧ d g f≤d k f
  · obtain ⟨x,y,z,ns,ok⟩ := apex hg hf hk fg.symm gk fk.symm e'.1 e'.2; exact ⟨x,y,z,ns.trans (by ext; simp [nodes]; tauto),ok⟩
  obtain ⟨x,y,z,ns,ok⟩ := apex hk hf hg fk.symm gk.symm fg.symm (by omega) (by omega); exact ⟨x,y,z,ns.trans (by ext; simp [nodes]; tauto),ok⟩

/-- A shared root in one valued algebraic closure of the given field. The
menu is *global per physical pair*, and the load is distinct old sites. -/
theorem shared (F : Frame (G C) B s t a b) (U : Signed (G C) B s a) (down : Falling T t)
    {ε : ℝ} (he : 0<ε) (big : 128≤ε*size T) (dense : ε*(size T)^2≤mass T) :
    let φ := algebraMap K (AlgebraicClosure K); let Z := B.map φ
    ∃ (V : ValuationSubring (AlgebraicClosure K)) (D : Gauge (AlgebraicClosure K) V.ValueGroup),
      (∀ x : K, x≠0 → D.At (C.ord x) (φ x)) ∧ ∃ p∈T.pins, ∃ q∈T.pins, ∃ o∈probeList (Z.pin p) (Z.pin q),
        ε^3/32000000*(size T)^2 ≤ (tested T (fun o => Tag T t (highTag D (φ s) o ∘ Z.pin) (Y D o ∘ Z.pin)) o).card := by
  let φ := algebraMap K (AlgebraicClosure K); obtain ⟨V,D,faith⟩ := prolong C φ
  exact ⟨V,D,faith,shared_probe (fun _ _ => probeList_card ..) (routes F U down φ D faith) he big dense⟩
end
end PlaceEqual
