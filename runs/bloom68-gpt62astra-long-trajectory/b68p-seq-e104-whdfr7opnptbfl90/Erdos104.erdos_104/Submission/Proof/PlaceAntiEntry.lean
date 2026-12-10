import Submission.Proof.PlaceAntiDiameter

/-! # From one-place order marks to one signed packet
Coarse reciprocal boxes are two matched unary tags. At the signed split,
all three Cartesian pair exposures are one; the diffuse cost is cubic-moment,
not an injectivity assumption on the pin reductions. -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset
open scoped Classical
universe u
variable {K : Type u} [Field K] {T : Table} {C : Clock K} {B : Raw K T}
set_option backward.isDefEq.respectTransparency false

abbrev Model (P : {K : Type u} → [Field K] → {T : Table} → Clock K → Raw K T → Prop) (T : Table) :=
  ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k) (B : Raw K T), P C B
abbrev Packets := Model (@Packet.{u})

def ZeroMarks (C : Clock K) (B : Raw K T) := ∀ h∈T.sites, AntiAt (G C) B 0 h

def Coarse (C : Clock K) (B : Raw K T) := ZeroMarks C B ∧ ∀ f∈T.sites, ∀ g∈T.sites,
  (G C).Near 0 (B.z f-B.z g) ∧ (G C).Near 0 (B.w f-B.w g)

def signature (C : Clock K) (B : Raw K T) (h : ℂ) : Sig C.k := (point C (B.site h),rd C (B.z h)-rd C (B.pole h 0))

theorem sig_read (H : ZeroMarks C B) {h} (hh : h∈T.sites) :
    SignAt (point C (B.pin (T.w h 0))) (point C (B.pin (T.w h 1))) (signature C B h) ∧
      (signature C B h).1.1=rd C (B.pole h 2) := by
  obtain ⟨a,b,⟨n,hn,v⟩,d⟩ := H h hh
  have r := res_add (rd_near a.le) (rd_near b.le)
  rw [show B.sp h 0+B.sp h 1=B.defect h by unfold Raw.sp Raw.defect; ring] at r
  have e := r.unique (deep_res.mp d)
  exact ⟨⟨read_round C (B.bar h hh 0) (clock_ord a),read_round C (B.bar h hh 1) (clock_ord b),rfl,by dsimp [point,signature]; linear_combination e⟩,rd_close C (show 0<C.ord (B.sp h 2) by rw [clock_ord v]; exact hn)⟩

theorem expose_unique {I : Type*} (z : ℂ → I) {i j : Fin 3} (ok : ∀ f∈T.sites, ∀ g∈T.sites, ∀ h∈T.sites, ∀ k∈T.sites,
    T.w f i=T.w h i → T.w g j=T.w k j → z f=z g → z h=z k → z f=z h) : Exposure T z i j 1 := by
  apply expose_by; intro p q
  by_cases ex : ∃ f∈T.sites, ∃ g∈T.sites, T.w f i=p ∧ T.w g j=q ∧ z f=z g
  · obtain ⟨h,hh,k,hk,hi,kj,hck⟩ := ex
    exact ⟨{z h},by simp,fun f hf g hg fi gj fg => mem_singleton.mpr (ok f hf g hg h hh k hk (fi.trans hi.symm) (gj.trans kj.symm) fg hck)⟩
  · exact ⟨∅,by simp,fun f hf g hg a b e => False.elim (ex ⟨f,hf,g,hg,a,b,e⟩)⟩

theorem sig_exposure [CharZero C.k] (H : ZeroMarks C B) : let z := signature C B
    Exposure T z 0 1 1 ∧ Exposure T z 0 2 1 ∧ Exposure T z 1 2 1 := by
  let z := signature C B; let p i := point C (B.pin i)
  have mix {f g} (hf:f∈T.sites) (hg:g∈T.sites) (e:z f=z g) : SignAt (p (T.w f 0)) (p (T.w g 1)) (z f) := by
    obtain ⟨a,_,s,_⟩ := (sig_read H hf).1; obtain ⟨_,b,_,t⟩ := (sig_read H hg).1
    exact ⟨a,e ▸ b,s,e ▸ t⟩
  have lowhi {f h} (hf:f∈T.sites) (hh:h∈T.sites) (x : (z f).1.1=(z h).1.1) (i : Fin 3) (hi:i≠2) (same:T.w f i=T.w h i) : z f=z h := by
    have a := (sig_read H hf).1; have b := (sig_read H hh).1
    have eqv {p : Point C.k} (v : Bar (z f).1 p) (u : Bar (z h).1 p) : (z f).1=(z h).1 := Prod.ext x (v.read.symm.trans ((congrArg (graph p) x).trans u.read))
    fin_cases i
    · change T.w f 0=T.w h 0 at same
      have b' : Bar (z h).1 (p (T.w f 0)) := same ▸ b.1
      exact Prod.ext (eqv a.1 b') (by rw [a.2.2.1,b.2.2.1]; change (z f).1.1-_= (z h).1.1-_; rw [same,x])
    · change T.w f 1=T.w h 1 at same
      have b' : Bar (z h).1 (p (T.w f 1)) := same ▸ b.2.1
      apply Prod.ext (eqv a.2.1 b'); apply neg_injective; rw [← a.2.2.2,← b.2.2.2]; change (z f).1.1-_= (z h).1.1-_; rw [same,x]
    · exact False.elim (hi rfl)
  have high {f g h k} (hg:g∈T.sites) (hk:k∈T.sites) (same:T.w g 2=T.w k 2) (a:z f=z g) (b:z h=z k) : (z f).1.1=(z h).1.1 := by
    rw [a,b,(sig_read H hg).2,(sig_read H hk).2]; exact congrArg (fun i => rd C (B.s i)) same
  exact ⟨expose_unique z (fun _ hf _ hg _ hh _ hk a b e j => (mix hf hg e).unique (by norm_num) (a ▸ b ▸ mix hh hk j)),
    expose_unique z (fun _ hf _ hg _ hh _ hk a b e j => lowhi hf hh (high hg hk b e j) 0 (by decide) a),
    expose_unique z (fun _ hf _ hg _ hh _ hk a b e j => lowhi hf hh (high hg hk b e j) 1 (by decide) a)⟩

theorem coarse_law (packet : Law Packets.{u}) : Law (Model (@Coarse.{u})) := by
  apply split_law packet.relative 1; intro η hp; refine ⟨(3/η^2+4)^2,sq_nonneg _,fun T ⟨K,inst,C,cz,B,H,near⟩ => ?_⟩
  let z := signature C B; have ex := sig_exposure H
  refine ⟨Sig C.k,z,ex.1,ex.2.1,ex.2.2,fun u _ => ?_,cubic_bill (sig_count (by norm_num : (2:C.k)≠0) (point C ∘ B.pin) z (fun _ hh => (sig_read H hh).1)) hp⟩
  let S := fiber T z u; have hs : S⊆T.sites := fiber_sub ..
  have eq {f g} (hf:f∈S) (hg:g∈S) : z f=z g := (fiber_eq hf).trans (fiber_eq hg).symm
  have v {f} (hf:f∈S) (i : Fin 3) (hi:i≠2) : (G C).At 0 (B.sp f i) := by fin_cases i <;> first | exact (H f (hs hf)).left | exact (H f (hs hf)).right | exact False.elim (hi rfl)
  have polar {f g} (hf:f∈S) (hg:g∈S) (i : Fin 3) (hi:i≠2) : (G C).Near 0 (B.pole f i-B.pole g i) := near_chain (near_flip (v hf i hi).le) (near_chain (near _ (hs hf) _ (hs hg)).1 (v hg i hi).le)
  have zx {f g} (hf:f∈S) (hg:g∈S) : rd C (B.z f)=rd C (B.z g) := congrArg (fun u : Sig C.k => u.1.1) (eq hf hg)
  have sp {f g} (hf:f∈S) (hg:g∈S) : (z f).2=(z g).2 := congrArg Prod.snd (eq hf hg)
  refine ⟨K,inst,C,cz,B.cut hs,fun h hh => ?_,fun _ hf _ hg => (rd_same (near _ (hs hf) _ (hs hg)).1).mp (zx hf hg),fun _ hf _ hg => (rd_same (near _ (hs hf) _ (hs hg)).2).mp (congrArg (fun u : Sig C.k => u.1.2) (eq hf hg)),?_,?_⟩
  · exact ⟨(H h (hs hh)).left,(H h (hs hh)).right,(H h (hs hh)).high,(H h (hs hh)).opp⟩
  · intro f hf g hg; apply (rd_same (polar hf hg 0 (by decide))).mp; have e := sp hf hg; change rd C (B.z f)-_=rd C (B.z g)-_ at e; rw [zx hf hg] at e; exact sub_right_inj.mp e
  · intro f hf g hg; apply (rd_same (polar hf hg 1 (by decide))).mp; have a := (sig_read H (hs hf)).1.2.2.2; have b := (sig_read H (hs hg)).1.2.2.2
    change rd C (B.z f)-rd C (B.pole f 1)= -(z f).2 at a; change rd C (B.z g)-rd C (B.pole g 1)= -(z g).2 at b
    rw [zx hf hg,sp hf hg] at a; exact sub_right_inj.mp (a.trans b.symm)

/-- Two matched unary tags reduce to a prescribed-key law. -/
theorem matched_law {P Q : Table → Prop} (L : Law Q) (slots : ∀ T, P T → ∃ (I : Type*) (z l r : ℂ → I) (i j : Fin 3), i≠j ∧
    (∀ h∈T.sites,z h=l (T.w h i)) ∧ (∀ h∈T.sites,z h=r (T.w h j)) ∧ ∀ u, Q (T.restrict (fiber T z u) (fiber_sub ..))) : Law P := by
  intro ε he; let δ := ε/4; let η := δ*ε/2; have hd : 0<δ := by dsimp [δ]; positivity
  have hp : 0<η := by dsimp [η]; positivity
  obtain ⟨M,hM,cap⟩ := L η hp; refine ⟨M/δ,by positivity,fun T H => ?_⟩
  obtain ⟨I,z,l,r,i,j,ne,hl,hr,cert⟩ := slots T H
  have bill := menu_bill T z l r ne hl hr hd (by positivity : 0≤η*(size T)^2+M) (fun u => (cap _ (cert u)).trans (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (T.used_subset (fiber_sub T z u)))) 2) hp.le) _))
  apply bill.trans_eq; rw [add_div,show η*(size T)^2/δ=ε/2*(size T)^2 by dsimp only [η]; field_simp]; dsimp [δ]; ring

theorem zero_law (packet : Law Packets.{u}) : Law (Model (@ZeroMarks.{u})) := by
  apply matched_law (coarse_law packet); rintro T ⟨K,inst,C,cz,B,H⟩
  let key (p : Point K) := (ballKey (G C) 0 p.1,ballKey (G C) 0 p.2); let z := key ∘ B.site
  have eq h (hh:h∈T.sites) i (v : (G C).At 0 (B.sp h i)) : z h=key (B.pin (T.w h i)) :=
    Prod.ext (key_eq.mpr v.le) (key_eq.mpr (by simpa only [Gauge.Near,neg_zero] using (v.opp (B.bar h hh i)).le))
  refine ⟨_,z,key ∘ B.pin,key ∘ B.pin,0,1,by decide,fun h hh => eq h hh _ (H h hh).left,fun h hh => eq h hh _ (H h hh).right,fun u => ?_⟩
  let S := fiber T z u; have hs : S⊆T.sites := fiber_sub ..
  refine ⟨K,inst,C,cz,B.cut hs,fun h hh => ⟨(H h (hs hh)).left,(H h (hs hh)).right,(H h (hs hh)).high,(H h (hs hh)).opp⟩,fun f hf g hg => ?_⟩
  have v : z f=z g := (fiber_eq hf).trans (fiber_eq hg).symm
  exact ⟨key_eq.mp (congrArg Prod.fst v),key_eq.mp (congrArg Prod.snd v)⟩

def Slotted (C : Clock K) (B : Raw K T) := ∀ h∈T.sites, AntiAt (G C) B (C.ord (B.sp h 1)) h

theorem scaled {d : ℤ} {h : ℂ} (H : AntiAt (G C) B d h) : AntiAt (G C) (B.scaleBy (C.π^d) (zpow_ne_zero _ C.pi_ne)) 0 h := by
  let r := C.π^d; have v := pi_scale C d; let Z := B.scaleBy r (zpow_ne_zero _ C.pi_ne)
  have sp i : Z.sp h i=B.sp h i/r := by dsimp [Z,Raw.scaleBy,scale,Raw.sp,Raw.z,Raw.pole,Raw.s,Raw.defect]; ring
  have df : Z.defect h=B.defect h/r := by dsimp [Z,Raw.scaleBy,scale,Raw.sp,Raw.z,Raw.pole,Raw.s,Raw.defect]; ring
  obtain ⟨a,b,⟨n,gt,c⟩,op⟩ := H; change AntiAt _ Z _ _
  refine ⟨by rw [sp]; simpa using a.div v,by rw [sp]; simpa using b.div v,⟨n-d,by omega,sp 2 ▸ c.div v⟩,?_⟩
  rw [df,div_eq_mul_inv]; simpa using deep_mul op v.inv

def fork [CharZero C.k] (H : Slotted C B) : Fork T (fun h => C.ord (B.sp h 1)) := by
  let D := G C; let c h := C.ord (B.sp h 1); let P p := B.s p; let v h i := P (T.w h i)
  let balls h := T.pins.filter (fun p => D.Near (c h) (P p-v h 0))
  have sep {h} (hh : h∈T.sites) {i j : Fin 3} (ne : i≠j) : D.At (c h) (v h i-v h j) := by
    exact (H h hh).sep (two_at C) ne
  refine ⟨balls,fun p q => D.tag (P q-P p),fun _ => filter_subset ..,fun h hh => mem_filter.mpr ⟨T.pin_mem _ hh 1,(sep hh (by decide : (1:Fin 3)≠0)).le⟩,?_,?_⟩
  · intro f _ g _ eq le p hp; obtain ⟨hp,hb⟩ := mem_filter.mp hp; refine mem_filter.mpr ⟨hp,?_⟩
    change D.Near (c f) (P p-P (T.w f 0)) at hb; rw [eq] at hb; exact hb.trans (D.anti.antitone le)
  · intro h hh p hp; have hp' := (mem_filter.mp hp).2
    have near (i : Fin 3) : D.Near (c h) (v h i-P p) := by
      have v0 : D.Near (c h) (v h 0-P p) := by change D.v _ ≤ _; rw [← neg_sub (P p),Valuation.map_neg]; exact hp'
      by_cases eq : i=0
      · exact eq ▸ v0
      · have le := D.v.map_add (v h i-v h 0) (v h 0-P p); rw [sub_add_sub_cancel,(sep hh eq)] at le; exact le.trans (max_le le_rfl v0)
    have pair {i j : Fin 3} (ne : i≠j) : D.At (c h) (v h i-P p) ∨ D.At (c h) (v h j-P p) := by
      by_contra! neg; have a := lt_of_le_of_ne (near i) neg.1; have b := lt_of_le_of_ne (near j) neg.2
      have le := D.v.map_sub (v h i-P p) (v h j-P p); rw [sub_sub_sub_cancel_right,sep hh ne] at le; exact le.not_gt (max_lt a b)
    have pair' (i j : Fin 3) (ne : i≠j) := (pair ne).imp Gauge.At.tag Gauge.At.tag
    have a := pair' 0 1 (by decide); have b := pair' 0 2 (by decide); have c' := pair' 1 2 (by decide); dsimp only; tauto

theorem entry_law (packet : Law Packets.{u}) : Law (Model (@Slotted.{u})) := by
  intro ε he; obtain ⟨L,hL,menus⟩ := fork_menu (ε:=ε/2) (half_pos he)
  let η := ε/(2*(L+1)); have hp : 0<η := by dsimp [η]; positivity
  obtain ⟨K₀,hK,cap⟩ := zero_law packet η hp
  refine ⟨L*K₀,by positivity,fun T ⟨K,inst,C,cz,B,H⟩ => ?_⟩
  let c h := C.ord (B.sp h 1); obtain ⟨U,hu,off⟩ := menus (fork H)
  let S := T.sites.filter (fun h => c h∈U); have toU : Set.MapsTo c S U := fun h hh => (mem_filter.mp hh).2
  have cell (r : ℤ) : ((S.filter (fun h => c h=r)).card:ℝ) ≤ η*(size T)^2+K₀ := by
    let F := S.filter (fun h => c h=r); have hs : F⊆T.sites := (filter_subset ..).trans (filter_subset ..)
    let Z := (B.cut hs).scaleBy (C.π^r) (zpow_ne_zero _ C.pi_ne)
    have b := cap (T.restrict F hs) ⟨K,inst,C,cz,Z,fun h hh => by
      have vr : c h=r := (mem_filter.mp hh).2; have v := H h (hs hh); change AntiAt _ _ (c h) h at v; rw [vr] at v
      exact scaled (B:=B.cut hs) ⟨v.left,v.right,v.high,v.opp⟩⟩
    exact b.trans (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (T.used_subset hs))) 2) hp.le) _)
  have inside : (S.card:ℝ) ≤ L*(η*(size T)^2+K₀) := by
    rw [card_eq_sum_card_fiberwise toU,Nat.cast_sum]; exact (sum_le_sum (fun r (_:r∈U) => cell r)).trans (by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hu (by positivity))
  have eq : (S.card:ℝ)+((T.sites.filter (fun h => c h∉U)).card:ℝ)=mass T := by exact_mod_cast card_filter_add_card_filter_not (s:=T.sites) (fun h => c h∈U)
  have ηeq : η*(2*(L+1))=ε := div_mul_cancel₀ _ (by positivity)
  nlinarith only [inside,eq,off,mul_le_mul_of_nonneg_right (show L*η≤ε/2 by linarith) (sq_nonneg (size T))]
end
end PlaceAnti
