import Submission.Proof.RectRun17
/-! Arithmetic at *real* edges and at the used keys for common core/histogram tests.
A single actual child in the band controls the physical window even at a different probe. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.RectRun17
open Finset Filter ShelfFiscal17 ShellPrice17 BookCost17 Box21
open Brun18.DelMeso Brun18.DelMeso.Keys
noncomputable section
open scoped Classical
attribute [local irreducible] Meso17.scale Meso17.wheel Meso17.lower Meso17.upper Meso17.head Meso17.tags
    band gridW meshBase w threshold

/-- Units on the full genuine forbidden-prime bank (even if an individual test uses
only a small sampled subset), and positivity at an edge of the canonical box. -/
lemma child_facts {R J W:ℕ} {bad:Finset Pair} {t:Box21.Key} {α:ℝ}
    (den:Dense bad R J (avoids W.primesLE) α t) {u:Pair} (hu:u∈edges bad t) :
    0 < CloudBook.stride t.1 u ∧ ∀ p∈W.primesLE,(CloudBook.stride t.1 u).Coprime p := by
  have h := mem_product.mp (den.natural hu)
  have d := mem_filter.mp h.1; have e:=mem_filter.mp h.2
  have d0 : 0 < u.1 := (by positivity : 0<2^t.2.1).trans_le (mem_Ico.mp d.1).1
  have e0 : 0 < u.2 := (by positivity : 0<2^t.2.2).trans_le (mem_Ico.mp e.1).1
  refine ⟨Nat.mul_pos (Nat.mul_pos den.level.1 d0) e0,?_⟩
  intro p hp; have prime:=(Nat.mem_primesLE.mp hp).2
  apply Nat.Coprime.symm <| prime.coprime_iff_not_dvd.mpr ?_
  intro dv
  rcases prime.dvd_mul.mp dv with dv|dv
  · rcases prime.dvd_mul.mp dv with dv|dv
    · exact den.level.2.2 p hp dv
    · exact d.2 p hp dv
  · exact e.2 p hp dv

/-- Recover the true child needed to price windows of the fixed parent key. No test
truth at every candidate offset and no full-`Tests` premise. -/
lemma used_child {κ:Type*} (a:ℤ) (H g j W:ℕ) (bad:Finset Pair) (t:Box21.Key) (d:Scheme ℕ κ)
    (s:ℕ) (k:κ) {i:ℕ} (shelf:d.probes s=Meso17.shell i) {y:Pair}
    (hy:y∈(run a H g j W bad t).active d s k) :
    ∃q∈Meso17.shell i,(y.1*q,y.2)∈edges bad t ∧
      q∈((run a H g j W bad t).book d).found s k y := by
  let x:=run a H g j W bad t
  have pos : 0≤x.θ := by unfold x run threshold; positivity
  obtain ⟨_,_,q,hq,found,_,_⟩ := CloudBook.exists_deletion hy pos (fun q h=>
    (Meso17.shell_info (shelf ▸ h : q∈Meso17.shell i)).1.pos)
    (show (x.book d).found s k y ⊆ children (d.probes s) x.B y from filter_subset ..)
  exact ⟨q,shelf ▸ hq,(mem_filter.mp (mem_filter.mp found).1).2,found⟩

lemma used_facts {κ:Type*} (a:ℤ) {H g j W:ℕ} {bad:Finset Pair} {t:Box21.Key} {J R:ℕ} {α:ℝ}
    (den:Dense bad R J (avoids W.primesLE) α t) (d:Scheme ℕ κ)
    (s:ℕ) (k:κ) {i:ℕ} (shelf:d.probes s=Meso17.shell i) {y:Pair}
    (hy:y∈(run a H g j W bad t).active d s k) :
    let m:=CloudBook.stride t.1 y
    let x:=run a H g j W bad t
    0 < m ∧ (∀p∈W.primesLE,m.Coprime p) ∧
      ∀p∈W.primesLE,p∣d.period s k → IsUnit (((x.sig d s k y).u:ℕ):ZMod p) := by
  obtain ⟨q,hq,hc,_⟩:=used_child a H g j W bad t d s k shelf hy
  obtain ⟨mpos,copr⟩:=child_facts den hc
  rw [Scheme.child_stride] at mpos copr
  dsimp only
  have c p (hp:p∈W.primesLE) := (copr p hp).of_dvd_left (dvd_mul_right ..)
  exact ⟨Nat.pos_of_mul_pos_right mpos,c,fun p hp hm=>residues_unit (-a) hm (c p hp)⟩

/-- Small-bank roughness at *all* hypothetical children of a heavy parent, and actual
unit data for the ZMod Arc API. -/
lemma pivot_facts {g:ℕ} (hg:0<g) : ∀ᶠH:ℕ in atTop, ∀W:ℕ, W≤(gridW g H)^2 →
    ∀ i∈band 5 H,∀q∈Meso17.shell i, q.Prime ∧ W<q ∧ ∀p∈W.primesLE, q.Coprime p := by
  filter_upwards [deep_shells 5 (by decide) 2] with H hs W hW i hi q hq
  have lt: W < q := hW.trans_lt ((Nat.pow_le_pow_left (gridW_le hg H) 2).trans_lt ((hs i hi).2.trans_lt (qlevel hq).1))
  have qp := (Meso17.shell_info hq).1
  exact ⟨qp,lt,fun p hp=> (Nat.coprime_primes qp (Nat.mem_primesLE.mp hp).2).mpr (ne_of_gt ((Nat.mem_primesLE.mp hp).1.trans_lt lt))⟩

/-- Uniformly for all pivots in the band, not just a specific `q`: the entire period
of *each* tested mask is no larger than the summation length in fixed-phase rarity. -/
lemma period_fits {g:ℕ} (hg:0<g) (C:ℕ) :
    ∀ᶠH:ℕ in atTop, ∀i∈band 5 H,∀q∈Meso17.shell i, Real.exp (C*(gridW g H:ℝ)) < q := by
  have top : ∀ᶠH:ℕ in atTop, (1:ℝ) ≤ Real.log (w H:ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp wheeltop)).eventually_ge_atTop 1
  filter_upwards [Meso17.scale_tends.eventually (Meso17.cheap_core C),top] with H h l i hi q hq
  have v : (gridW g H:ℝ) ≤ w H := by exact_mod_cast gridW_le hg H
  have cc : C*(gridW g H:ℝ) ≤ C*(w H:ℝ)*(Real.log (w H:ℝ))^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) C),
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) l) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (Nat.cast_nonneg (α:=ℝ) (w H)))]
  apply (Real.exp_le_exp.mpr cc).trans_lt
  change Real.exp _ < _
  apply (by simpa only [w] using h : Real.exp _ < (Meso17.lower 5 (Meso17.scale H):ℝ)).trans_le
  exact_mod_cast ((shell_bounds hi).1.trans (qlevel hq).1.le)

private lemma compare_floor {m z Z:ℕ} (hz:0<z) (le:Z≤8*z) (a b:ℕ)
    (a_max:a ≤ m/z+1) (b_min:m/Z ≤ b) (hZ:0<Z) : a ≤ 8*(b+1) := by
  have mtop:= (Nat.lt_mul_div_succ m hZ).trans_le (Nat.mul_le_mul le (Nat.succ_le_succ b_min))
  have step : m/z < 8*(b+1) := (Nat.div_lt_iff_lt_mul hz).mpr (by nlinarith only [mtop])
  omega

/-- Change the tested prime and replace the actual digit by *either* rounded
length of its catalog. There is no factor of a period and no `j ∈ range q` headache. -/
theorem pivot_windows {m z Z i:ℕ} (hz:z∈Meso17.shell i) (hZ:Z∈Meso17.shell i) (v:ℕ) :
    let n:=count m v z
    n ≤ 8*(m/Z+1) ∧ m/Z+1 ≤ 8*(n+1) := by
  have a:=qlevel hz; have b:=qlevel hZ
  have z0:=(Meso17.shell_info hz).1.pos; have Z0:=(Meso17.shell_info hZ).1.pos
  have c: m/z ≤ count m v z ∧ count m v z ≤ m/z+1 := by unfold count; split <;> omega
  exact ⟨compare_floor z0 (by omega) _ _ c.2 le_rfl Z0,compare_floor Z0 (by omega) _ _ le_rfl c.1 z0⟩

/-- An actual found child supplies a witness whose length controls BOTH possible
rounded lengths at *every* pivot. In particular no fictitious-`menu` lower bound is used. -/
lemma used_window {κ:Type*} (a:ℤ) {H g j W:ℕ} {bad:Finset Pair} {t:Box21.Key} {R J:ℕ} {α:ℝ}
    (den:Dense bad R J (avoids W.primesLE) α t) (d:Scheme ℕ κ)
    (s:ℕ) (k:κ) {i:ℕ} (shelf:d.probes s=Meso17.shell i) {y:Pair}
    (hy:y∈(run a H g j W bad t).active d s k) :
    ∃ z∈d.probes s, (y.1*z,y.2)∈edges bad t ∧ ∀q∈d.probes s,
    let n0:=length (-a) H (CloudBook.stride t.1 (y.1*z,y.2))
    let par:=((run a H g j W bad t).sig d s k y).n
    n0≤8*(par/q+1) ∧ par/q+1≤8*(n0+1) := by
  obtain ⟨z,hz,hc,_⟩:=used_child a H g j W bad t d s k shelf hy
  have mpos:=(used_facts a den d s k shelf hy).1
  refine ⟨z,shelf ▸ hz,hc,?_⟩
  intro q hq; dsimp only
  rw [Scheme.child_stride,pivot_length (-a) H mpos (Meso17.shell_info hz).1.pos]
  exact pivot_windows hz (shelf ▸ hq) _

/-- Physical exponents in the probe window are available automatically at all the
real parent signatures. The two rounded lengths need only sacrifice a factor 8+O(1). -/
theorem admissible_windows {κ:Type*} {g:ℕ} (hg:0<g) {c:ℝ} (hc:0<c) (L:ℕ) :
    ∀ᶠH:ℕ in atTop,∀(W j:ℕ)(a:ℤ)(bad:Finset Pair)(t:Box21.Key)(R J:ℕ)(α:ℝ),
    Dense bad R J (avoids W.primesLE) α t →
    (∀u∈edges bad t, (gridW g H:ℝ)^c ≤ (length (-a) H (CloudBook.stride t.1 u):ℝ) ∧
      length (-a) H (CloudBook.stride t.1 u) ≤ (gridW g H)^L) →
    ∀(d:Scheme ℕ κ)(s:ℕ)(k:κ)(i:ℕ), d.probes s=Meso17.shell i →
    ∀y∈(run a H g j W bad t).active d s k,∀q∈d.probes s,
      let par:=((run a H g j W bad t).sig d s k y).n
      (gridW g H:ℝ)^(c/2) ≤ ((par/q:ℕ):ℝ) ∧ par/q+1≤(gridW g H)^(L+1) := by
  have gt : Tendsto (fun H=>(gridW g H:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (grid_tends hg)
  have g2 := ((tendsto_rpow_atTop (half_pos hc)).comp gt).eventually_ge_atTop 16
  filter_upwards [g2,(grid_tends hg).eventually_ge_atTop 16] with H l lp W j a bad t R J α den len d s k i hs y hy q hq
  obtain ⟨z,_,hz,cb⟩:=used_window a den d s k hs hy
  obtain ⟨g1,g2⟩:=cb q hq; obtain ⟨l0,u0⟩:=len _ hz
  let n:=length (-a) H (CloudBook.stride t.1 (y.1*z,y.2))
  let p:=((run a H g j W bad t).sig d s k y).n/q
  let w:=gridW g H
  change n ≤ 8*(p+1) at g1; change p+1 ≤ 8*(n+1) at g2
  change (16:ℝ) ≤ (w:ℝ)^(c/2) at l
  change (w:ℝ)^c ≤ n at l0; change n≤w^L at u0
  change (w:ℝ)^(c/2) ≤ (p:ℝ) ∧ p+1≤w^(L+1)
  have wpos:0<w := by change 16≤w at lp; omega
  have qe : (w:ℝ)^c=((w:ℝ)^(c/2))^2 := by rw [sq,←Real.rpow_add (by exact_mod_cast wpos : 0<(w:ℝ))]; ring_nf
  constructor
  · rw [qe] at l0
    have less : (n:ℝ) ≤ 8*((p:ℝ)+1) := by exact_mod_cast g1
    nlinarith only [l0,less,mul_self_nonneg ((w:ℝ)^(c/2)-16),l]
  · have h1:1≤w^L := Nat.one_le_pow _ _ wpos
    change 16≤w at lp
    calc p+1≤8*(w^L+1) := g2.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ u0))
         _ ≤ w^L*w := by nlinarith only [Nat.mul_le_mul_left (w^L) lp,h1]
         _ = _ := (pow_succ w L).symm

/-- Exact fiscal/physical inputs for *one* actual parent signature at a proposed probe.
All offsets, not just the true pivot digit, satisfy the window bound. -/
structure Ready (C L w W q m : ℕ) (v:Keys.Key) (M:ℕ) (c:ℝ) : Prop where
  prime : q.Prime
  large : W < q
  parent_pos : 0 < m
  fits : Real.exp (C*(w:ℝ)) < q
  units : ∀p∈W.primesLE,m.Coprime p ∧ q.Coprime p ∧ (m*q).Coprime p ∧ (p∣M → IsUnit (v.u:ZMod p))
  both : (w:ℝ)^(c/2) ≤ ((v.n/q:ℕ):ℝ) ∧ v.n/q+1 ≤ w^(L+1)
  window : ∀j:ℕ, (w:ℝ)^(c/2) ≤ (count v.n j q:ℝ) ∧ count v.n j q ≤ w^(L+1)

/-- Discharges the local arithmetic side conditions before evaluating the actual two
sparse/F0 formulas on an arbitrary common scheme (no assumption that it detects or is rare). -/
theorem ready {κ:Type*} {g:ℕ} (hg:0<g) {c:ℝ} (hc:0<c) (L C:ℕ) :
    ∀ᶠH:ℕ in atTop,∀(W j:ℕ)(a:ℤ)(bad:Finset Pair)(t:Box21.Key)(R J:ℕ)(α:ℝ), W≤(gridW g H)^2 →
    Dense bad R J (avoids W.primesLE) α t →
    (∀u∈edges bad t, (gridW g H:ℝ)^c ≤ (length (-a) H (CloudBook.stride t.1 u):ℝ) ∧
      length (-a) H (CloudBook.stride t.1 u) ≤ (gridW g H)^L) →
    ∀(d:Scheme ℕ κ)(s:ℕ)(k:κ)(i:ℕ), i∈band 5 H → d.probes s=Meso17.shell i →
    ∀y∈(run a H g j W bad t).active d s k,∀q∈d.probes s,
      Ready C L (gridW g H) W q (CloudBook.stride t.1 y) ((run a H g j W bad t).sig d s k y) (d.period s k) c := by
  filter_upwards [admissible_windows (κ:=κ) hg hc L,pivot_facts hg,period_fits hg C] with H win piv expfit W j a bad t R J α hW den lens d s k i hi probe y hy q hq
  let v := (run a H g j W bad t).sig d s k y
  have pf:=piv W hW i hi q (probe ▸ hq)
  have u:=used_facts a den d s k probe hy
  have t:=win W j a bad t R J α den lens d s k i probe y hy q hq
  refine ⟨pf.1,pf.2.1,u.1,expfit i hi q (probe ▸ hq),fun p hp=>⟨u.2.1 p hp,pf.2.2 p hp,
    Nat.Coprime.mul_left (u.2.1 p hp) (pf.2.2 p hp),u.2.2 p hp⟩,t,?_⟩
  intro j
  have h1 : v.n/q ≤ count v.n j q ∧ count v.n j q ≤ v.n/q+1 := by unfold count; split <;> omega
  exact ⟨t.1.trans (by exact_mod_cast h1.1),h1.2.trans t.2⟩

end
end Erdos970.RectRun17
