import Submission.Proof.PlaceAntiEntry

/-! # A prescribed-depth anchor and its coarse boxes
Use `w-1/(z-s)` for the coarse boxes in both alternatives. On a full
packet the A graph is Lipschitz with factor at most `ρ^d`, whereas the
inverse high is nonexpanding. Thus even the Cartesian A/high exposure is
one (two genuine roots are not needed for this particular exposure). -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset Research104.PlaceShort
open scoped Classical
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {T : Table} {C : Clock K} {B : Raw K T} {D : Gauge K Γ} {d : ℤ} {s : K}
set_option backward.isDefEq.respectTransparency false

abbrev jj (s : K) (p : Point K) (z : K) := graph p z-rx s z
abbrev y (s : K) (B : Raw K T) (h : ℂ) := ry s (B.site h)
abbrev vertex (s : K) (B : Raw K T) (h : ℂ) := 2*B.z h-s-B.pole h 1

theorem bend_value {x u : K} {p : Point K} (hx : D.At 0 (x-s)) (hu : D.At 0 (u-s)) (hp : D.At 0 (x-p.1)) (hq : D.At 0 (u-p.1)) :
    D.v (jj s p x-jj s p u)=D.v (x-u)*D.v (s-p.1)*D.v (x+u-s-p.1) := by
  have e := val_bend D.v (by simpa [Gauge.At] using hx) (by simpa [Gauge.At] using hp) (by simpa [Gauge.At] using hu) (by simpa [Gauge.At] using hq)
  rwa [show jj s p x-jj s p u=bend s p.1 x-bend s p.1 u by unfold jj graph rx bend; simp only [one_div]; ring]

theorem flat_value {x u : K} {p : Point K} (hx : D.At 0 (x-s)) (hu : D.At 0 (u-s)) (hp : D.At 0 (x-p.1)) (hq : D.At 0 (u-p.1)) :
    D.v (jj s p x-jj s p u) ≤ D.v (x-u)*D.v (p.1-s) := by
  rw [bend_value hx hu hp hq,← neg_sub p.1 s,Valuation.map_neg]
  have sum := near_add hx.le hq.le
  rw [show (x-s)+(u-p.1)=x+u-s-p.1 by ring] at sum
  exact mul_le_of_le_one_right zero_le (by simpa [Gauge.Near] using sum)

theorem flat_deep {x u : K} {p : Point K} {i n : ℤ} (hx : D.At 0 (x-s)) (hu : D.At 0 (u-s)) (hp : D.At 0 (x-p.1)) (hq : D.At 0 (u-p.1))
    (delta : D.At n (x-u)) (anc : D.Deep i (p.1-s)) : D.Deep (n+i) (jj s p x-jj s p u) := by
  apply (flat_value hx hu hp hq).trans_lt; rw [delta,zpow_add₀ D.pos.ne']; exact mul_lt_mul_of_pos_left anc (zpow_pos D.pos _)

theorem vertex_near {h : ℂ} (v : D.Near d (B.defect h)) (a : D.Near d (B.pole h 0-s)) : D.Near d (vertex s B h) := by
  rw [show vertex s B h=B.defect h+(B.pole h 0-s) by unfold vertex Raw.defect; ring]; exact near_add v a

theorem vertex_at {h : ℂ} (v : D.At d (B.defect h)) (a : D.Deep d (B.pole h 0-s)) : D.At d (vertex s B h) := by
  rw [show vertex s B h=B.defect h+(B.pole h 0-s) by unfold vertex Raw.defect; ring]; exact v.add_small a

structure Anchor (C : Clock K) (B : Raw K T) (s : K) (d : ℤ) : Prop where
  packet : Packet C B
  dp : 0<d
  defAt : ∀ h∈T.sites, (G C).At d (B.defect h)
  low : ∀ h∈T.sites, (G C).Near d (B.pole h 0-s)

theorem Anchor.cut (A : Anchor C B s d) {S} (hs : S⊆T.sites) : Anchor C (B.cut hs) s d :=
  ⟨A.packet.cut hs,A.dp,fun _ hh => A.defAt _ (hs hh),fun _ hh => A.low _ (hs hh)⟩

theorem Anchor.base (A : Anchor C B s d) {h} (hh:h∈T.sites) : (G C).At 0 (B.z h-s) := by
  simpa only [sub_add_sub_cancel,Raw.sp] using (A.packet.mark _ hh).left.add_small ((A.low _ hh).deep A.dp)

theorem Anchor.delta (A : Anchor C B s d) {h} (hh:h∈T.sites) : (G C).Near d (vertex s B h) := vertex_near (A.defAt _ hh).le (A.low _ hh)

theorem halves {u : K} (two : D.At 0 2) (q : D.Near d (2*u)) : D.Near d u := by
  have h := near_div q two; simpa [two.nz] using h

theorem Anchor.middle [CharZero C.k] (A : Anchor C B s d) {f g} (hf:f∈T.sites) (hg:g∈T.sites) (eq:T.w f 1=T.w g 1) :
    (G C).Near d (B.z f-B.z g) ∧ (G C).Near (d+d) (y s B f-y s B g) := by
  let D := G C; have pole : B.pole f 1=B.pole g 1 := congrArg B.s eq
  have k₁ := near_sub (A.delta hf) (A.delta hg); have k₂ := near_add (A.delta hf) (A.delta hg)
  have z : D.Near d (B.z f-B.z g) := halves (two_at C) (by convert k₁ using 1; unfold vertex; rw [pole]; ring)
  have sum : D.Near d (B.z f+B.z g-s-B.pole f 1) := halves (two_at C) (by convert k₂ using 1; unfold vertex; rw [pole]; ring)
  have fj := B.bar f hf 1; have gj := B.bar g hg 1; rw [←eq] at gj
  have gx : D.At 0 (B.z g-B.pole f 1) := pole ▸ (A.packet.mark g hg).right
  have v := bend_value (D:=D) (p:=B.pin (T.w f 1)) (A.base hf) (A.base hg) (A.packet.mark f hf).right gx
  have near : D.Near 0 (s-B.pole f 1) := near_chain (A.base hf).flip.le (A.packet.mark f hf).right.le
  refine ⟨z,?_⟩
  change D.v ((B.w f-rx s (B.z f))-(B.w g-rx s (B.z g))) ≤ D.ρ^(d+d)
  unfold jj at v; rw [show graph _ (B.z f)=B.w f from fj.read,show graph _ (B.z g)=B.w g from gj.read] at v; rw [v,zpow_add₀ D.pos.ne']; exact mul_le_mul ((mul_le_of_le_one_right zero_le (by simpa [Gauge.Near] using near)).trans z) sum zero_le (zpow_nonneg D.pos.le _)

/-- Both high spokes are small at hits; their orders need not be supplied as
a function of the high label. -/
theorem high_shear {h g q : Point K} {i j : ℤ} (h₁ : Bar h q) (h₂ : Bar g q) (v₁ : D.At i (h.1-q.1)) (v₂ : D.At j (g.1-q.1))
    (ip : 0 < i) (jp : 0 < j) (h₀ : D.At 0 (h.1-s)) (g₀ : D.At 0 (g.1-s)) (ne : h.1≠g.1) :
    D.v (h.1-g.1)<D.v (ry s h-ry s g) := by
  have sm := (v₁.mul v₂).deep (show 0 < i+j by omega); have den : D.v ((h.1-q.1)*(g.1-q.1))<1 := by simpa [Gauge.Deep] using sm
  have val : D.v (h.2-g.2)=D.v (h.1-g.1)/D.v ((h.1-q.1)*(g.1-q.1)) := by rw [h₁.secant h₂,map_div₀,D.v.map_neg]
  have lt : D.v (h.1-g.1)<D.v (h.2-g.2) := by rw [val,lt_div_iff₀ (D.v.pos_iff.mpr (mul_ne_zero h₁.xn h₂.xn))]; exact mul_lt_of_lt_one_right (D.v.pos_iff.mpr (sub_ne_zero.mpr ne)) den
  have ph : D.v (rx s h.1-rx s g.1)=D.v (h.1-g.1) := by rw [rx_diff h₀.nz g₀.nz,map_div₀,D.v.map_neg,D.v.map_mul,h₀,g₀]; simp
  rw [show ry s h-ry s g=(h.2-g.2)-(rx s h.1-rx s g.1) by unfold ry; ring,D.v.map_sub_eq_of_lt_left (ph.trans_lt lt)]; exact lt

theorem Anchor.hi (A : Anchor C B s d) {f g} (hf:f∈T.sites) (hg:g∈T.sites) (ne:f≠g) (e:T.w f 2=T.w g 2) :
    C.v (B.z f-B.z g)<C.v (y s B f-y s B g) := by
  obtain ⟨i,ip,v⟩ := (A.packet.mark _ hf).high; obtain ⟨j,jp,u⟩ := (A.packet.mark _ hg).high
  exact high_shear (B.bar _ hf 2) (e ▸ B.bar _ hg 2) v (show (G C).At j (B.z g-B.pole f 2) by rw [show B.pole f 2=B.pole g 2 from congrArg B.s e]; exact u) ip jp (A.base hf) (A.base hg) (B.apart hf hg ne e)

def boxKey (C : Clock K) (B : Raw K T) (s : K) (d : ℤ) (h : ℂ) := (ballKey (G C) d (B.z h),ballKey (G C) (d+d) (y s B h))
theorem box_eq {f g} : boxKey C B s d f=boxKey C B s d g ↔ (G C).Near d (B.z f-B.z g) ∧ (G C).Near (d+d) (y s B f-y s B g) := by rw [boxKey,boxKey,Prod.mk.injEq,key_eq,key_eq]

theorem bridge_max (v : Valuation K Γ) {x y z u : K} {r : Γ} (h : v (x-y)≤r) (j : v (z-u)≤r) : v (x-z)≤max r (v (y-u)) := by
  have eq : (x-y)+(y-u)-(z-u)=x-z := by ring
  exact eq ▸ v.map_sub_le (v.map_add_le (h.trans (le_max_left ..)) (le_max_right ..)) (j.trans (le_max_left ..))

theorem Anchor.boxes [CharZero C.k] (A : Anchor C B s d) : let key := boxKey C B s d
    Exposure T key 0 1 1 ∧ Exposure T key 0 2 1 ∧ Exposure T key 1 2 1 ∧ (cells T key).card≤T.pins.card := by
  let key := boxKey C B s d; have mid {f g} (hf:f∈T.sites) (hg:g∈T.sites) (eq:T.w f 1=T.w g 1) : key f=key g := box_eq.mpr (A.middle hf hg eq)
  have ac : Exposure T key 0 2 1 := by
    apply expose_unique; intro f hf g hg h hh k hk e₀ e₂ fg hk'
    let D := G C; let r := D.ρ^d; let v := C.v
    have ⟨fx,fy⟩ := box_eq.mp fg; have ⟨hx,hy⟩ := box_eq.mp hk'
    have lx := bridge_max v fx hx; have ly := bridge_max v (near_flip fy) (near_flip hy)
    have high : v (B.z g-B.z k)≤v (y s B g-y s B k) := by rcases eq_or_ne g k with rfl|ne; simp; exact (A.hi hg hk ne e₂).le
    have left := flat_value (D:=D) (p:=B.pin (T.w f 0)) (A.base hf) (A.base hh) (A.packet.mark f hf).left (show D.At 0 (B.z h-B.pole f 0) by rw [show B.pole f 0=B.pole h 0 from congrArg B.s e₀]; exact (A.packet.mark h hh).left)
    have fh := B.bar f hf 0; have hh' : Bar (B.site h) (B.pin (T.w f 0)) := e₀ ▸ B.bar h hh 0
    change v (_-_)≤_ at left; unfold jj at left; rw [fh.read,hh'.read] at left
    have yl : v (y s B f-y s B h)≤v (B.z f-B.z h)*r := left.trans (mul_le_mul_of_nonneg_left (A.low f hf) zero_le)
    have rp : r<1 := by simpa [r,D] using (G C).anti A.dp
    have r2 : D.ρ^(d+d)=r*r := zpow_add₀ D.pos.ne' ..
    have xnear : D.Near d (B.z f-B.z h) := by
      by_contra! neg; change ¬v _≤r at neg; have gt := lt_of_not_ge neg
      have lx' := (le_max_iff.mp lx).resolve_left neg
      have w := (lx'.trans high).trans ly
      have w' := (le_max_iff.mp w).resolve_left (not_le_of_gt ((r2.trans_le (mul_le_of_le_one_right zero_le rp.le)).trans_lt gt))
      exact (not_lt_of_ge (w'.trans yl)) (mul_lt_of_lt_one_right (lt_of_le_of_lt zero_le gt) rp)
    apply box_eq.mpr; refine ⟨xnear,?_⟩; change v _≤_; rw [r2]; exact yl.trans (mul_le_mul_of_nonneg_right xnear zero_le)
  let : DecidableEq (Quotient (ballRel (G C) d) × Quotient (ballRel (G C) (d+d))) := Classical.decEq _
  obtain ⟨R,sub,inj,c⟩ := representatives T.sites key
  refine ⟨expose_unique key (fun _ _ _ hg _ _ _ hk _ e fg hk' => fg.trans ((mid hg hk e).trans hk'.symm)),ac,expose_unique key (fun _ hf _ _ _ hh _ _ e _ _ _ => mid hf hh e),?_⟩
  change (T.sites.image key).card≤_; rw [←c]; exact card_le_card_of_injOn (fun h => T.w h 1) (fun h hh => T.pin_mem h (sub hh) 1) (fun _ hf _ hg e => inj hf hg (mid (sub hf) (sub hg) e))

end
end PlaceAnti
