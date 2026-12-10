import Submission.E66ProfilePhysical

/-! Exact identification of the literal smaller-site-ordered key set in one
pair of physical snapshots. The midpoint macro is excluded before any row
lookup. The era tests are actual calendar tests, not candidate labels. -/
set_option autoImplicit false
noncomputable section
namespace E66ProfilePhysical
open E66Certificate E66Layout E66Cohort E66Time Finset Filter
open scoped Classical
variable {req : Requests} (F : Factory req) (z : Policy)

theorem keepEra {s a c : ℕ} (ha : F.time.cut 0≤a) (era : (F.physical z).era a=s)
    (idx : (F.physical z).idx s c=(F.physical z).idx s a) : (F.physical z).era c=s := by
  change F.time.era a=s at era; change F.time.era c=s
  have G := F.time_geometry
  have hold := (G.era_eq_iff ha).mp era
  have hi := G.macro_iff.mp hold
  change c/(F.schedule.layout s).period=a/(F.schedule.layout s).period at idx
  rw [F.period_eq] at idx
  have bounds := G.macro_iff.mpr (show F.time.cut s/F.time.Q s ≤ c/F.time.Q s ∧ c/F.time.Q s < F.time.cut (s+1)/F.time.Q s from idx ▸ hi)
  exact (G.era_eq_iff ((G.cut_strictMono.monotone (Nat.zero_le s)).trans bounds.1)).mpr bounds

theorem center_eq_floor {n : ℕ} (hm : F.time.cut 0 ≤ n/2) :
    center (F.physical z) n=(n/2)/F.time.Q (F.time.era (n/2))*F.time.Q (F.time.era (n/2)) := by
  let e := F.time.era (n/2)
  have G := F.time_geometry
  have hlo : eraStart (F.physical z) (n/2) ≤ F.time.cut e := Nat.find_min' _ (G.era_cut e)
  have h := (G.macro_iff.mp (G.era_bounds hm)).1
  change F.time.cut e / F.time.Q e ≤ (n/2) / F.time.Q e at h
  have le := Nat.mul_le_mul_right (F.time.Q e) h
  rw [Nat.div_mul_cancel (F.time.Q_dvd_cut e)] at le
  change max _ ((n/2)/(F.schedule.layout e).period*(F.schedule.layout e).period)=_
  rw [F.period_eq,max_eq_right (hlo.trans le)]

/-- One dyadic arithmetic check. Both fields hold eventually on *every*
factory, including a stronger choice of slow clocks. -/
structure Ready (k : ℕ) : Prop where
  first : F.time.cut 0≤nearStart k
  fit : ∀ a, nearStart k≤a → a<2^(k+1) → ((F.physical z).layout ((F.physical z).era a)).period ≤ nearStart k

theorem ready_eventually : ∀ᶠ k : ℕ in atTop, Ready F z k := by
  filter_upwards [F.near_dyads z,nearStart_tendsto.eventually_ge_atTop (F.time.cut 0)] with k hk hfirst
  refine ⟨hfirst,fun a ha hb => ?_⟩
  exact (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<2) _)).trans (hk a ha hb).2

theorem keep_clip {s t n m a b c d k : ℕ} (h : Ready F z k) (hn : n∈band k)
    (sum : a+b=n) (sum' : c+d=m) (ord : a<b) (lo : nearStart k≤a) (hi : a<center (F.physical z) n)
    (el : (F.physical z).era a=s) (er : (F.physical z).era b=t)
    (il : (F.physical z).idx s c=(F.physical z).idx s a) (ir : (F.physical z).idx t d=(F.physical z).idx t b)
    (cut : center (F.physical z) n/((F.physical z).layout s).period=center (F.physical z) m/((F.physical z).layout s).period) :
    (F.physical z).era c=s ∧ (F.physical z).era d=t ∧ c∈near (F.physical z) m k ∧ c<d := by
  let P := F.physical z
  let Q := (P.layout s).period
  have pos : 0<Q := (P.layout s).period_pos
  have L := (mem_Ico.mp hn).2
  have ab := center_le P n
  have hfirst := h.first.trans lo
  have e₁ := keepEra F z hfirst el il
  have e₂ := keepEra F z (hfirst.trans ord.le) er ir
  have fit := h.fit a lo (by omega)
  rw [el] at fit
  have hd : Q ∣ nearStart k := pow_dvd_pow (2:ℕ) ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp fit)
  have H : Q ∣ center P n := by
    have hmid := F.time.era_mono (a:=a) (b:=n/2) (by omega)
    change F.time.era a=s at el; rw [el] at hmid
    change (F.schedule.layout s).period ∣ center (F.physical z) n
    rw [F.period_eq,center_eq_floor F z (by omega)]
    exact (F.time_geometry.Q_dvd_Q hmid).trans (dvd_mul_left ..)
  change c/Q=a/Q at il; change center P n/Q=center P m/Q at cut
  have hcl : nearStart k ≤ c := by
    have v := Nat.div_le_div_right (c:=Q) lo; rw [←il] at v
    simpa only [Nat.div_mul_cancel hd] using (Nat.le_div_iff_mul_le pos).mp v
  have hcu : c<center P m := by
    have v : a/Q < center P n/Q := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.div_mul_cancel H])
    rw [cut,←il] at v
    exact ((Nat.div_lt_iff_lt_mul pos).mp v).trans_le (Nat.div_mul_le_self ..)
  exact ⟨e₁,e₂,mem_Ico.mpr ⟨hcl,hcu⟩,by have := center_le P m; omega⟩

def good (P : SitePlan) (τ : Shift) (bad : Predicate.Test) (k n : ℕ) :=
  (near P n k ∩ (P.host τ).pool n).filter (Predicate.smooth P bad n)

def outside (P : SitePlan) (bad : Predicate.Test) (k n : ℕ) := (near P n k).filter (fun a => ¬Predicate.smooth P bad n a)

theorem good_eq_sdiff (P : SitePlan) (τ : Shift) (bad : Predicate.Test) (k n : ℕ) :
    good P τ bad k n=(near P n k \ outside P bad k n) ∩ (P.host τ).pool n := by
  ext a; constructor
  · intro h; obtain ⟨hs,hg⟩ := mem_filter.mp h
    obtain ⟨hl,hp⟩ := mem_inter.mp hs
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hl,fun hb => (mem_filter.mp hb).2 hg⟩,hp⟩
  · intro h; obtain ⟨hd,hp⟩ := mem_inter.mp h
    obtain ⟨hl,hh⟩ := mem_sdiff.mp hd
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hl,hp⟩,by by_contra hn; exact hh (mem_filter.mpr ⟨hl,hn⟩)⟩

def slice (P : SitePlan) (τ : Shift) (bad : Predicate.Test) (k n s t : ℕ) :=
  ((good P τ bad k n).filter fun a => P.era a=s ∧ P.era (n-a)=t).image ((P.host τ).edge n)

theorem mem_slice {P : SitePlan} {τ : Shift} {bad : Predicate.Test} {k n s t : ℕ} {v : ℕ × ℕ} :
    v∈slice P τ bad k n s t ↔ ∃ a b, a+b=n ∧ a<b ∧ a∈near P n k ∧ P.era a=s ∧ P.era b=t ∧
      P.allowedAt τ s a ∧ P.allowedAt τ t b ∧ Predicate.side P bad s t n a b ∧ Predicate.side P bad t s n b a ∧
      (P.keyAt s a,P.keyAt t b)=v := by
  simp only [slice,good,mem_image,mem_filter,mem_inter,Host.pool,mem_range]
  constructor
  · rintro ⟨a,⟨⟨⟨hn,_,ord,hp,hp'⟩,hgood⟩,rfl,rfl⟩,hv⟩
    exact ⟨a,n-a,by omega,ord,hn,rfl,rfl,hp,hp',hgood.1,hgood.2,hv⟩
  · rintro ⟨a,b,hab,ord,hn,rfl,rfl,hp,hp',h₁,h₂,hv⟩
    have eq : n-a=b := by omega
    refine ⟨a,⟨⟨⟨hn,by omega,by rwa [eq],hp,?_⟩,?_⟩,rfl,by rw [eq]⟩,?_⟩
    · rw [eq]; exact hp'
    · simpa only [Predicate.smooth,eq] using And.intro h₁ h₂
    · change (P.keyAt _ _,P.keyAt _ (n-a))=v; rwa [eq]

theorem slice_sub {n m k s t : ℕ} {τ : Shift} (bad : Predicate.Test) (hk : Ready F z k) (hn : n∈band k)
    (h : (chart F z s t).Like F z bad n m) : slice (F.physical z) τ bad k n s t ⊆ slice (F.physical z) τ bad k m s t := by
  intro v hv
  obtain ⟨a,b,hs,hord,hnear,hel,her,al,ar,sl,sr,hkey⟩ := mem_slice.mp hv
  obtain ⟨c,d,hs',H,J,sl',sr'⟩ := paired F z bad h hs al ar sl sr
  obtain ⟨el,er,hd,hord'⟩ := keep_clip F z hk hn hs hs' hord (mem_Ico.mp hnear).1 (mem_Ico.mp hnear).2 hel her H.idx J.idx h.edgeCut
  exact mem_slice.mpr ⟨c,d,hs',hord',hd,el,er,H.allowed,J.allowed,sl',sr',(Prod.ext H.key J.key).trans hkey⟩

theorem slice_eq {n m k s t : ℕ} {τ : Shift} (bad : Predicate.Test) (hk : Ready F z k) (hn : n∈band k) (hm : m∈band k)
    (h : (chart F z s t).encode F z bad (2^(k+1)) n=(chart F z s t).encode F z bad (2^(k+1)) m) :
    slice (F.physical z) τ bad k n s t = slice (F.physical z) τ bad k m s t :=
  Subset.antisymm (slice_sub F z bad hk hn ((chart F z s t).like_of_eq (mem_Ico.mp hn).2.le (mem_Ico.mp hm).2.le h))
    (slice_sub F z bad hk hm ((chart F z s t).like_of_eq (mem_Ico.mp hm).2.le (mem_Ico.mp hn).2.le h.symm))

end E66ProfilePhysical
