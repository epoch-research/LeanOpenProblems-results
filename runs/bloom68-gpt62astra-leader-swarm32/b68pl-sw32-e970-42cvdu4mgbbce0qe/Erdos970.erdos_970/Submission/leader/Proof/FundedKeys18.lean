import Submission.Proof.Keys18
import Submission.Proof.ShelfFiscal17

/-!
# From fiscally funded shells to the deleted-parent dictionary

`receipt_of_paid` projects actual `Present17.Form`s to `(u,a)` and only the actual
`leftOver` sites to exceptional strides. `funded_receipts` specializes the uniform
callback of `ShelfFiscal17.funded` to the CRT digit and the catalog of one fixed key.
`funded_dictionary` collects such receipts for all keys on matching shells.

`H` in the two eventual theorems is the outer fiscal scale; `N` bounds the graph
coordinates and pays for the exceptions. `L` bounds the length at actual children.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Brun18.DelMeso.Keys.Run
open Finset Filter Erdos970
noncomputable section

variable {ι κ : Type*}

section Paid
variable {D : Finset Pt} {H G E : ℕ} (P : ShelfFiscal17.Paid D H G E)
    (box : ∀ t ∈ D, 0 < t.1 ∧ t.1.natAbs ≤ H)

/-- The fiscal host supplies its own slope witness. Hosts with the same pair
`(u,a)` are charged only once by the key dictionary. -/
def receipt_of_paid : Receipt D H G E := by
  classical
  refine receipt_of_forms D P.hosts Present17.Form.u Present17.Form.a Present17.Form.s
    P.count ?_ box (Present17.leftOver D P.hosts) ?_ P.price ?_
  · intro f hf
    obtain ⟨hu, _, hU, _, hA⟩ := P.bounded f hf
    exact ⟨hu, hU, hA⟩
  · intro t ht
    exact (Present17.mem_leftOver.mp ht).1
  · intro t ht h
    by_contra! hnone
    exact h (Present17.mem_leftOver.mpr ⟨ht, hnone⟩)

@[simp] theorem receipt_of_paid_F : (receipt_of_paid P box).F =
    P.hosts.image (fun f ↦ (f.u, f.a)) := rfl

@[simp] theorem receipt_of_paid_X : (receipt_of_paid P box).X =
    (Present17.leftOver D P.hosts).image (fun t ↦ t.1.toNat) := rfl

/-- In an abscissa-injective graph the exceptional charge has exactly the
original multiplicity, not merely an upper bound by the fiscal charge. -/
theorem receipt_of_paid_X_card (inj : Set.InjOn (Prod.fst : Pt → ℤ) D) :
    (receipt_of_paid P box).X.card = (Present17.leftOver D P.hosts).card := by
  rw [receipt_of_paid_X]
  apply card_image_of_injOn
  intro t ht r hr he
  have htD := (Present17.mem_leftOver.mp ht).1
  have hrD := (Present17.mem_leftOver.mp hr).1
  apply inj htD hrD
  change t.1.toNat = r.1.toNat at he
  calc t.1 = (t.1.toNat : ℤ) := (Int.toNat_of_nonneg (box t htD).1.le).symm
       _ = (r.1.toNat : ℤ) := by exact_mod_cast he
       _ = r.1 := Int.toNat_of_nonneg (box r hrD).1.le
end Paid

/-- Dummy parent strides need not be positive. Every site in this key's graph
comes from an active parent, so its positive abscissa really is in the box. -/
theorem graph_abscissae (x : Run) (d : Scheme ι κ) {N L : ℕ} (hx : x.Admissible N L)
    (s : ι) (k : κ) (v : Key) (hq : ∀ q ∈ d.probes s, 0 < q) :
    ∀ t ∈ x.graph d s k v, 0 < t.1 ∧ t.1.natAbs ≤ N := by
  intro t ht
  obtain ⟨y, hy, _, rfl⟩ := (x.graph_iff ..).1 ht
  obtain ⟨hm, hN⟩ := x.active_bounds d hx s k hq hy
  change 0 < (CloudBook.stride x.g y : ℤ) ∧ (CloudBook.stride x.g y : ℤ).natAbs ≤ N
  exact ⟨by exact_mod_cast hm, hN⟩

/-- At every fiscal scale in the eventual set, the same funding works for every
matching shell, comparable graph height, admissible run and fixed key.
The size hypothesis concerns `catalog` itself, with its offset-dependent length. -/
theorem funded_receipts {a g K : ℕ} (a0 : 0 < a) (a1 : a + 1 < 16) (g0 : 0 < g)
    (k0 : 0 < K) (A : ℕ) {E : ℕ → ℕ} (expense : ShelfFiscal17.Small E) :
    ShelfFiscal17.Small (ShelfFiscal17.envelope a A E) ∧
    ∀ᶠ H : ℕ in atTop, ∀ j ∈ ShelfFiscal17.band a H, ∀ N : ℕ, H ≤ N^K → N ≤ H^K →
      ∀ h : ℕ, 0 < h → h ≤ ShelfFiscal17.gridW g H ^ A →
      ∀ (x : Run) (d : Scheme ι κ) (s : ι) (k : κ) (v : Key) (L : ℕ),
      d.probes s = Meso17.shell j → x.Admissible N L → 1 ≤ (h : ℝ) * x.θ →
      (∀ q ∈ d.probes s, (catalog (d.test s k q) (d.period s k) q v).card *
        ShelfFiscal17.gridW g H ^ (2*A+8) ≤ q) →
      Nonempty (Receipt (x.graph d s k v) N (ShelfFiscal17.envelope a A E H) (E H)) := by
  obtain ⟨hsmall, hevent⟩ := ShelfFiscal17.funded a0 a1 g0 k0 A expense
  refine ⟨hsmall, ?_⟩
  filter_upwards [hevent] with H pay
  intro j hj N hHN hNH h hpos hgrid x d s k v L hscope hx hθ hsize
  have hq (q) (hq : q ∈ d.probes s) : 0 < q :=
    (Meso17.shell_info (hscope ▸ hq)).1.pos
  obtain ⟨hinj, hbox, hmod, hhits⟩ := x.funded_args d hx s k v h hθ hq
  rw [hscope] at hsize hmod hhits
  obtain ⟨P⟩ := pay j hj N hHN hNH h hpos hgrid (x.graph d s k v) hinj hbox
    x.tag (fun q ↦ catalog (d.test s k q) (d.period s k) q v) (fun q ↦ (x.b : ZMod q))
    hsize hmod hhits
  exact ⟨receipt_of_paid P (x.graph_abscissae d hx s k v hq)⟩

/-- Return the actual `CloudBook.Catalog.Covers` and the bounds for its entries.
Each used probe set must be an f349 shell of this band; different scheme indices
may select different shells. The menu uses the maximum *actual* probe, so no
extra prime bound or key-membership proof is requested from the caller. -/
theorem funded_dictionary {a g K : ℕ} (a0 : 0 < a) (a1 : a + 1 < 16) (g0 : 0 < g)
    (k0 : 0 < K) (A : ℕ) {E : ℕ → ℕ} (expense : ShelfFiscal17.Small E) :
    ShelfFiscal17.Small (ShelfFiscal17.envelope a A E) ∧
    ∀ᶠ H : ℕ in atTop, ∀ N : ℕ, H ≤ N^K → N ≤ H^K →
      ∀ (x : Run) (d : Scheme ι κ) (L : ℕ), x.Admissible N L → 0 < x.g →
      (∀ s ∈ d.bands, ∃ j ∈ ShelfFiscal17.band a H, d.probes s = Meso17.shell j) →
      (∀ s ∈ d.bands, ∀ k ∈ d.tests, 0 < d.period s k) →
      1 ≤ ((ShelfFiscal17.gridW g H ^ A : ℕ) : ℝ) * x.θ →
      let Q := fun s ↦ (d.probes s).sup id
      let G := ShelfFiscal17.envelope a A E H
      (∀ s ∈ d.bands, ∀ k ∈ d.tests, ∀ v ∈ menu (d.period s k) (Q s * (L+1)),
        ∀ q ∈ d.probes s, (catalog (d.test s k q) (d.period s k) q v).card *
          ShelfFiscal17.gridW g H ^ (2*A+8) ≤ q) →
      ∃ C : CloudBook.Catalog ι κ Key,
        (∀ s k, C.keys s k = menu (d.period s k) (Q s * (L+1))) ∧
        (∀ s k v y, C.group s k v y ↔ x.sig d s k y = v) ∧
        C.Covers (x.book d) x.A x.g x.S x.E (rep x.b) x.θ ∧
        ∀ s ∈ d.bands, ∀ k ∈ d.tests, ∀ v ∈ C.keys s k,
          (C.F s k v).card ≤ G^3 ∧
          (∀ f ∈ C.F s k v, 0 < f.1 ∧ f.1 ≤ 4*G^8 ∧ f.2.natAbs ≤ 8*N*G^8) ∧
          C.X s k v ⊆ Icc 1 N ∧ (E H)^2 * (C.X s k v).card ≤ N := by
  obtain ⟨hsmall, hevent⟩ := funded_receipts (ι := ι) (κ := κ) a0 a1 g0 k0 A expense
  refine ⟨hsmall, ?_⟩
  filter_upwards [hevent] with H receipts
  intro N hHN hNH x d L hx hg hscope hp hθ Q G hsize
  apply x.dictionary d Q hx hg hp
  · intro s hs q hq
    obtain ⟨j, _, hj⟩ := hscope s hs
    exact ⟨(Meso17.shell_info (hj ▸ hq)).1.pos, le_sup (f := id) hq⟩
  · intro s hs k hk v hv
    obtain ⟨j, hj, heq⟩ := hscope s hs
    have hpos : 0 < ShelfFiscal17.gridW g H ^ A := by
      by_contra! hz
      norm_num [Nat.eq_zero_of_le_zero hz] at hθ
    exact receipts j hj N hHN hNH _ hpos le_rfl x d s k v L heq hx hθ (hsize s hs k hk v hv)

end
end Brun18.DelMeso.Keys.Run
