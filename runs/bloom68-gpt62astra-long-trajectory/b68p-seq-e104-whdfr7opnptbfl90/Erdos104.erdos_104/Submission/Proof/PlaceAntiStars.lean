import Submission.Proof.PlaceAntiProbe

/-! # Orienting and sharing strict-reference probes -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {K L Γ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ] {T : Table} {C : Clock K} {B : Raw K T} {s : K}

def ETag (T : Table) (c μ x y : ℂ → ℤ) (f : ℂ) := c f=μ (T.w f 1) ∧ y (T.w f 0)=x (T.w f 2)+c f
def VTag (T : Table) (c x y : ℂ → ℤ) (f : ℂ) := x (T.w f 2)=c f ∧ y (T.w f 0)=2*c f

theorem routes [CharZero C.k] [IsAlgClosed L] (H : StrictRef C B s) (U : NonCancel C B s)
    (φ : K →+* L) (D : Gauge L Γ) (faith : ∀ x : K,x≠0 → D.At (C.ord x) (φ x)) :
    let Z := B.map φ; let c := B.depth C
    Routes T c (fun p q => probeList (Z.pin p) (Z.pin q)) (fun o f =>
      ETag T c (pivotTag T c) (X D o ∘ Z.pin) (Y D o ∘ Z.pin) f ∨ VTag T c (X D o ∘ Z.pin) (Y D o ∘ Z.pin) f) := by
  let Z := B.map φ; let c := B.depth C; let d f g := C.ord (B.z f-B.z g); let s' := φ s
  have mp {n : ℤ} {x : K} (v : (G C).At n x) : D.At n (φ x) := clock_ord v ▸ faith x v.nz
  have mdp {n : ℤ} {x : K} (v : (G C).Deep n x) : D.Deep n (φ x) := by
    by_cases eq : x=0
    · rw [eq,map_zero]; exact deep_zero ..
    · exact (faith _ eq).deep ((G C).anti.lt_iff_gt.mp ((clock_at C _ eq).symm.trans_lt v))
  have twoMap : φ 2=2 := by rw [← one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]
  have mpv f : φ (vertex s B f)=vertex s' Z f := by simp [vertex,Z,s',twoMap,Raw.z,Raw.pole,Raw.s,Raw.map,mapPt]
  have cv {f} (hf:f∈T.sites) : D.At (c f) (vertex s' Z f) := mpv f ▸ mp (H.base hf).2.2
  have base {f} (hf:f∈T.sites) : D.At 0 (Z.z f-s') := by simpa [Z,s',Raw.map,mapPt,Raw.z,map_sub] using mp (H.base hf).2.1
  have low {f} (hf:f∈T.sites) : D.Deep (c f) (Z.pole f 0-s') := by simpa [Z,s',Raw.map,mapPt,Raw.pole,Raw.s] using mdp (H.strict f hf)
  have hi {f} (hf:f∈T.sites) : ∃ b:ℤ,0 < b ∧ D.At b (Z.sp f 2) := by
    obtain ⟨b,g,v⟩ := (H.packet.mark f hf).high; exact ⟨b,g,by simpa [Z,Raw.map,mapPt,Raw.sp,Raw.z,Raw.pole,Raw.s] using mp v⟩
  have mi {f} (hf:f∈T.sites) : D.At 0 (Z.sp f 1) := by simpa [Z,Raw.map,mapPt,Raw.sp,Raw.z,Raw.pole,Raw.s] using mp (H.packet.mark _ hf).right
  have two : D.At 0 2 := by simpa [twoMap] using mp (two_at C)
  dsimp only
  intro m F hF G' hG K' hK el
  let S := star T m; let μ := preferred S c
  have st {a} (ha:a∈S) : a∈T.sites := (mem_filter.mp ha).1
  have md {a} (ha:a∈S) : T.w a 1=m := (mem_filter.mp ha).2
  have pol {a} (ha:a∈S) : Z.pole a 1=Z.s m := congrArg Z.s (md ha)
  have middle {a} (ha:a∈S) : Bar (Z.site a) (Z.pin m) := md ha ▸ Z.bar a (st ha) 1
  have vm {f} (hf:f∈S) : D.At 0 (Z.z f-Z.s m) := pol hf ▸ mi (st hf)
  have ds {f g} (hf:f∈S) (hg:g∈S) (ne:f≠g) : D.At (d f g) (Z.z f-Z.z g) := by
    simpa [Z,Raw.z,Raw.map,mapPt,d] using faith _ (sub_ne_zero.mpr (B.apart (st hf) (st hg) ne ((md hf).trans (md hg).symm)))
  have dc (f g) : d f g=d g f := by dsimp only [d,Clock.ord]; rw [← Audit104.Height.Valuation.ord_neg,neg_sub]
  have su {f g} (hf:f∈S) (hg:g∈S) : D.At (min (c f) (c g)) (Z.z f+Z.z g-s'-Z.s m) := by
    have e := mp (U f (st hf) g (st hg)); rw [map_add,mpv,mpv] at e; unfold vertex at e; rw [pol hf,pol hg] at e
    have q := e.div two; simpa only [sub_zero,←show (2*Z.z f-s'-Z.s m+(2*Z.z g-s'-Z.s m))/2=Z.z f+Z.z g-s'-Z.s m by field_simp [two.nz]; ring] using q
  let good (f g k : ℂ) := ∃ o∈probeList (Z.pin (T.w g 0)) (Z.pin (T.w k 2)), ETag T c (pivotTag T c) (X D o ∘ Z.pin) (Y D o ∘ Z.pin) f ∨ VTag T c (X D o ∘ Z.pin) (Y D o ∘ Z.pin) f
  have run {f g k} (hf:f∈S) (hg:g∈S) (hk:k∈S) (fg:f≠g) (fk:f≠k) (kg:k≠g) (cf:c f≤c g) (ck:c f≤c k) (ap:d f g=d f k) (le:d f g≤d k g) (tag:c f=μ ∨ d f g=c f) : good f g k := by
    obtain ⟨b,fb,vb⟩ := hi (st hf); obtain ⟨q,kb,vq⟩ := hi (st hk)
    have sf := su hf hg; rw [min_eq_left cf] at sf
    have ms : D.At 0 (s'-Z.s m) := by
      have z := (H.packet.mark f (st hf)).sep (two_at C) (by decide : (0:Fin 3)≠1)
      have zm : D.At 0 (Z.pole f 0-Z.pole f 1) := by simpa [Z,Raw.map,mapPt,Raw.pole,Raw.s] using mp z
      rw [pol hf] at zm; exact zm.changeLeft (deep_flip ((low (st hf)).trans (D.anti (H.base (st hf)).1)))
    have dx := ds hf hg fg; have deep := H.packet.zx f (st hf) g (st hg)
    have dp : 0<d f g := (G C).anti.lt_iff_gt.mp ((clock_at C _ (sub_ne_zero.mpr (B.apart (st hf) (st hg) fg ((md hf).trans (md hg).symm)))).symm.trans_lt deep)
    obtain ⟨o,mem,_,l,r⟩ := probe (middle hf) (middle hg) (middle hk) (Z.bar g (st hg) 0) (Z.bar k (st hk) 2) (Z.bar f (st hf) 0) (Z.bar f (st hf) 2)
      (base (st hf)) (base (st hg)) (base (st hk)) ms (vm hf) (vm hg) (vm hk) ((low (st hg)).trans_le (D.anti.antitone (min_le_right (c k) (c g)))) (low (st hf)) vb vq
      fb kb (H.base (st hf)).1 (lt_min (H.base (st hk)).1 (H.base (st hg)).1) dp le (le_min ck cf) dx (ap ▸ ds hf hk fk) (ds hk hg kg) sf (su hk hg)
    refine ⟨o,mem,?_⟩; rcases tag with tg|tg
    · refine Or.inl ⟨?_,?_⟩; change c f=preferred (star T (T.w f 1)) c; rw [md hf]; exact tg
      change D.tag _=D.tag _+c f; rw [r.tag,l.tag]
    · exact Or.inr ⟨r.tag.trans tg,by change D.tag _=2*c f; rw [l.tag,tg,two_mul]⟩
  have equ {f g k} (hf:f∈S) (hg:g∈S) (hk:k∈S) (fg:f≠g) (fk:f≠k) (kg:k≠g) (ef:c f=μ) (eg:c g=μ) (ek:c k=μ) (ap:d f g=d f k) (le:d f g≤d k g) := run hf hg hk fg fk kg (by omega) (by omega) ap le (Or.inl ef)
  have str {f g k} (hf:f∈S) (hg:g∈S) (hk:k∈S) (a:c f<c g) (b:c f<c k) (kg:k≠g) : good f g k := by
    have hit {g} (hg:g∈S) (lt:c f<c g) : d f g=c f := by
      have v := (cv (st hf)).sub_small ((cv (st hg)).deep lt); unfold vertex at v; rw [pol hf,pol hg] at v
      have q := v.div two; rw [show (2*Z.z f-s'-Z.s m-(2*Z.z g-s'-Z.s m))/2=Z.z f-Z.z g by field_simp [two.nz]; ring,sub_zero] at q
      exact (ds hf hg (fun e => lt.ne (congrArg c e))).unique q
    have fg : f≠g := fun e => a.ne (congrArg c e); have fk : f≠k := fun e => b.ne (congrArg c e)
    have norm := D.fork (ds hf hk fk).flip (ds hf hg fg).flip (ds hk hg kg); rw [hit hg a,hit hk b,min_self] at norm
    exact run hf hg hk fg fk kg a.le b.le ((hit hg a).trans (hit hk b).symm) ((hit hg a) ▸ norm) (Or.inr (hit hg a))
  obtain ⟨fg,fk,gk,eq|dif⟩ := el
  · obtain ⟨ef,eg,ek⟩ := eq; change c F=μ at ef; change c G'=μ at eg; change c K'=μ at ek
    have tri (f g k : ℂ) (hf : f∈S) (hg : g∈S) (hk : k∈S) (fg : f≠g) (fk : f≠k) (gk : g≠k) := D.fork (ds hf hk fk) (ds hg hk gk) (ds hf hg fg)
    have t₁ := tri F G' K' hF hG hK fg fk gk; have t₂ := tri F K' G' hF hK hG fk fg gk.symm; have t₃ := tri G' K' F hG hK hF gk fg.symm fk.symm
    have d₁ := dc K' G'; have d₂ := dc G' F; have d₃ := dc K' F
    by_cases e : d F G'=d F K' ∧ d F G'≤d K' G'
    · exact ⟨F,G',K',rfl,equ hF hG hK fg fk gk.symm ef eg ek e.1 e.2⟩
    by_cases e' : d G' F=d G' K' ∧ d G' F≤d K' F
    · exact ⟨G',F,K',by ext; simp [nodes]; tauto,equ hG hF hK fg.symm gk fk.symm eg ef ek e'.1 e'.2⟩
    exact ⟨K',F,G',by ext; simp [nodes]; tauto,equ hK hF hG fk.symm gk.symm fg.symm ek ef eg (by omega) (by omega)⟩
  · obtain ⟨n₁,n₂,n₃⟩ := dif
    rcases lt_or_gt_of_ne n₁ with a|a <;> rcases lt_or_gt_of_ne n₂ with b|b <;> rcases lt_or_gt_of_ne n₃ with d|d
    all_goals first | omega | exact ⟨F,G',K',rfl,str hF hG hK (by omega) (by omega) gk.symm⟩ | exact ⟨G',F,K',by ext; simp [nodes]; tauto,str hG hF hK (by omega) (by omega) fk.symm⟩ | exact ⟨K',F,G',by ext; simp [nodes]; tauto,str hK hF hG (by omega) (by omega) fg.symm⟩
end
end PlaceAnti
