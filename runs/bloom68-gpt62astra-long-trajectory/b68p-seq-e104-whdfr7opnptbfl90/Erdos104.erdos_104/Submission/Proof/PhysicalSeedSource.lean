import Submission.Proof.NonstationaryReflect
import Submission.Proof.HeightCalibratePhysical
import Submission.Proof.SecantZoomPhysical
import Submission.Proof.FiberPacketMesoTemplate

/-! A dense *numerical* subtable of the actual field readout, with the old
site and pin labels still recoverable. Nominate once per rich site, dedicate
roles, then thin the three pair projections. No generic table is input. -/
namespace Audit104.PhysicalSeed
noncomputable section
open Finset Patterns SecantFrames Nonstationary HeightCalibrate.Physical
open scoped Classical

/-- The source sequence and the one joint embedding of its coordinate field
are retained. `table.sites` is a subset, not a multiset of candidate triples. -/
structure Located (δ : ℝ) where
  q : ℕ
  m : ℕ
  template : Template q m
  collapses : template.Collapses
  frames : ∀ n, Frame template (shrinkScale n)
  embed : coordinateField (framePoints frames) →ₐ[ℚ] ℝ
  jet : RealJet template δ
  pin_read : ∀ i, jet.pin i = placed embed (.inl i)
  site_read : ∀ e, jet.center e = placed embed (.inr e)
  table : MesoPack.Table
  slots : Slotted table
  pins : table.pins ⊆ univ.map jet.cpin
  sites : table.sites ⊆ univ.map jet.csite
  retained : m ≤ 216*table.sites.card

private theorem nominate {q m : ℕ} {T : Template q m} {δ : ℝ} (J : RealJet T δ) :
    ∃ U : MesoPack.Table, U.pins = univ.map J.cpin ∧ U.sites = univ.map J.csite := by
  have embeds (j : Fin m) : Nonempty (Fin 3 ↪ T.val j) := Function.Embedding.nonempty_of_card_le (by simpa using T.2 j)
  let f (j : Fin m) (i : Fin 3) := J.cpin ((embeds j).some i)
  let w := Function.extend J.csite f (fun _ _ => (0:ℂ))
  have eq (j : Fin m) : w (J.csite j) = f j := J.csite.injective.extend_apply ..
  refine ⟨⟨univ.map J.cpin,univ.map J.csite,w,?_,?_,?_⟩,rfl,rfl⟩
  · rintro _ hz i; obtain ⟨j,_,rfl⟩ := mem_map.mp hz; rw [eq]; exact mem_map_of_mem _ (mem_univ _)
  · rintro _ hz; obtain ⟨j,_,rfl⟩ := mem_map.mp hz; rw [eq]; exact J.cpin.injective.comp (Subtype.val_injective.comp (embeds j).some.injective)
  · rintro _ hz i; obtain ⟨j,_,rfl⟩ := mem_map.mp hz; rw [eq]
    exact (PairRoots.coords.dist_map ..).trans ((J.incident j _).mp ((embeds j).some i).property)

theorem locate {q m : ℕ} {T : Template q m} (hc : T.Collapses) {δ : ℝ} (hd : 0 < δ) :
    ∃ W : Located δ, W.q=q ∧ W.m=m := by
  obtain ⟨F,f,J,hp,he⟩ := exists_readout hc hd
  obtain ⟨U,ps,ss⟩ := nominate J
  obtain ⟨V,hV,keep,color,roles⟩ := SecantZoom.dedicate U
  obtain ⟨Z,hZ,keep',linear⟩ := FiberPacket.Meso.simple_restriction U V hV
  let R := U.restrict Z (hZ.trans hV)
  have slot : Slotted R := ⟨color,fun e h i => roles e (hZ h) i,linear⟩
  have card : U.sites.card = m := by simp [ss]
  exact ⟨⟨q,m,T,hc,F,f,J,hp,he,R,slot,(U.used_subset (hZ.trans hV)).trans ps.subset,
    (hZ.trans hV).trans ss.subset,by change m ≤ 216*Z.card; omega⟩,rfl,rfl⟩

variable {δ : ℝ} (W : Located δ)

theorem Located.disjoint : Disjoint W.table.sites W.table.pins := by
  apply disjoint_left.mpr; intro x hx px
  obtain ⟨e,_,eq⟩ := mem_map.mp (W.sites hx); obtain ⟨i,_,pi⟩ := mem_map.mp (W.pins px)
  exact W.jet.separate i e (PairRoots.coords.injective (pi.trans eq.symm))

theorem Located.incidence (e : Fin W.m) (i : Fin W.q) : i ∈ W.template.val e ↔ dist (W.jet.csite e) (W.jet.cpin i) = 1 := by
  rw [W.jet.incident]; change dist _ _ = 1 ↔ dist (PairRoots.coords _) (PairRoots.coords _) = 1; rw [PairRoots.coords.dist_map]

theorem Located.detected {e f : ℂ} (he : e ∈ W.table.sites) (hf : f ∈ W.table.sites) (ne : e ≠ f) :
    W.jet.D (dist e f ^ 2) ≠ 0 := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp (W.sites he); obtain ⟨k,_,rfl⟩ := mem_map.mp (W.sites hf)
  have eq : dist (W.jet.csite j) (W.jet.csite k) = dist (W.jet.center j) (W.jet.center k) := PairRoots.coords.dist_map ..
  rw [eq]; exact W.jet.detected _ _ (fun h => ne (congrArg W.jet.csite h))

/-- Positive density independent of size and requested physical scale. The
pin count here is that of the trimmed *slotted* table, not padded by unused
columns of a template. -/
theorem dense_located (h : DenseCollapsingTemplates) : ∃ ε > (0:ℝ), ∀ N : ℕ, ∀ δ > (0:ℝ),
    ∃ W : Located δ, N ≤ W.table.pins.card ∧ ε*(W.table.pins.card:ℝ)^2 ≤ W.table.sites.card := by
  obtain ⟨C,hC,K,hK⟩ := h
  let a := 216*C; have ap : 0 < a := by dsimp [a]; omega
  refine ⟨(49*(a:ℝ))⁻¹,by positivity,?_⟩; intro N δ hd
  let k := max K (a*N^2+1)
  obtain ⟨T,coll⟩ := hK k (le_max_left ..)
  obtain ⟨W,hq,hm⟩ := locate coll hd
  have mass := (ceilDiv_le_iff_le_mul (show 0 < C from hC)).mp (le_refl (k^2 ⌈/⌉ C))
  have save : k^2 ≤ a*W.table.sites.card := mass.trans (by
    have u := Nat.mul_le_mul_left C W.retained; rw [hm] at u; dsimp [a]; nlinarith only [u])
  have size : W.table.pins.card ≤ 7*k := (card_le_card W.pins).trans_eq (by simp [hq])
  have square : W.table.pins.card^2 ≤ 49*a*W.table.sites.card := (Nat.pow_le_pow_left size 2).trans (by nlinarith only [save])
  have low : N ≤ W.table.pins.card := by
    by_contra! hn
    have u := save.trans (Nat.mul_le_mul_left a (W.table.sites_le.trans (Nat.pow_le_pow_left hn.le 2)))
    have v : a*N^2+1 ≤ k := le_max_right ..
    nlinarith only [v,u,Nat.zero_le ((k-1)^2),show k ≤ k^2 by simpa using Nat.le_self_pow (by decide : 2 ≠ 0) k]
  refine ⟨W,low,?_⟩; rw [← div_eq_inv_mul]; apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast (show W.table.pins.card^2 ≤ W.table.sites.card*(49*a) by rwa [mul_comm] at square)

end
end Audit104.PhysicalSeed
