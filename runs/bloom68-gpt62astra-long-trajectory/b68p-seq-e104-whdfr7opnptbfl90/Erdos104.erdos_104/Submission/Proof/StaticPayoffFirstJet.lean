import Submission.Proof.StaticPayoffRadial
import Submission.Proof.StaticPayoffGraph

/-! # Physical first-jet blocks and the integer Seven power under `RadialNe`

Blocks are chosen before the jets, walls, or even the table with that pin
pool. The reflected continuum formula is unchanged. A single discard set
works at every scale, allowing the static dyadic amplification to be used.
-/
namespace StaticPayoff
noncomputable section
open Finset MvPolynomial MateGate PacketBlock PacketBlock.Velocity Audit104.VelocityReflect
open PacketBlock.Seven (formatBudget scalePower coefficient)
open scoped Classical
variable {T : MesoPack.Table}

def captured (M : Layout T) (J : Jet T) (F G : Input) := T.sites.filter (fun z ↦
  eval ![M.left z,J.pinVel (M.left z)] F=0 ∧ eval ![M.right z,J.pinVel (M.right z)] G=0)

/-- Quantifier order as for the original first-jet blocks. The explicit
`excluded` set is useful when changing `r`. -/
theorem first_jet_blocks {L r m : ℕ} (pins : Finset ℂ) (hL : 0<L) (hr : 0<r) (sz : pins.card ≤ L*(r^2)^m) :
    ∃ l g : ℂ → Addr r m, (∀ j, (pins.filter (fun p ↦ l p=j)).card ≤ L) ∧
      (∀ j, (pins.filter (fun p ↦ g p=j)).card ≤ L) ∧
      ∀ {D : ℕ} (F G : Input) (hF : F ≠ 0) (hG : G ≠ 0) (df : F.totalDegree ≤ D) (dg : G.totalDegree ≤ D)
        {T : MesoPack.Table} (M : Layout T) (J : Jet T), T.pins = pins →
        let E := excluded J (Wall.ofMv F hF df) (Wall.ofMv G hG dg)
        ∀ c (S : Finset ℂ), S ⊆ captured M J F G \ E → (∀ z ∈ S, M.pivot z=c) →
          (S.image (fun z ↦ (l (M.left z),g (M.right z)))).card ≤ visits 12 (formatBudget D) r m := by
  let P := pins.image pt
  obtain ⟨l,g,_,hl,hg,vis⟩ := blocking (v := Fin 6 × Bool) P P hL hr m (card_image_le.trans sz) (card_image_le.trans sz)
  have cap (a : PacketBlock.Plane → Addr r m) (h : ∀ j, (P.filter (fun x ↦ a x=j)).card ≤ L) (j) :
      (pins.filter (fun p ↦ a (pt p)=j)).card ≤ L := by
    apply le_trans _ (h j); apply card_le_card_of_injOn pt _ (Function.LeftInverse.injective cx_pt).injOn
    intro p hp; exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  refine ⟨l ∘ pt,g ∘ pt,cap l hl,cap g hg,?_⟩; intro D F G hF hG df dg T M J eq E c S sub piv
  let U := Wall.ofMv F hF df; let W := Wall.ofMv G hG dg
  let V := Rel U W c (J.pinVel c)
  obtain ⟨f,hf,hd,fmt⟩ := Format.projected_format U W c (J.pinVel c)
  let rep := present V f fmt
  apply le_trans _ ((vis _ rep (both (finite_fibers U W c (J.pinVel c)))).trans ?_)
  · apply card_le_card; intro k hk; obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    obtain ⟨cap,notE⟩ := mem_sdiff.mp (sub hz); obtain ⟨site,onF,onG⟩ := mem_filter.mp cap
    have H := survives J M U W site notE ((value_fromMv F ..).trans onF) ((value_fromMv G ..).trans onG)
    rw [piv z hz] at H
    have lab := (M.labels z site).2
    exact mem_image.mpr ⟨(pt (M.left z),pt (M.right z)),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ (eq ▸ lab.1),mem_image_of_mem _ (eq ▸ lab.2)⟩,H⟩,rfl⟩
  · have de : TestCost rep.atoms ≤ formatBudget D := (tests_bound _).trans (Nat.mul_le_mul hf hd)
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; unfold visits price; gcongr

/-- Drop-in arithmetic: the discard bill and the powered survivor inequality
are the original ones, now on the static layout and the genuine numerical jet. -/
theorem first_jet_power_of_cap {k D N C : ℕ} (hk : 0<k) (M : Layout T) (J : Jet T) (hn : 0<T.pins.card)
    (cap : PacketCap T N) (rate : N^k ≤ C*T.pins.card^(2*k-1)) (F G : Input) (hF : F ≠ 0) (hG : G ≠ 0)
    (df : F.totalDegree ≤ D) (dg : G.totalDegree ≤ D) :
    ∃ E ⊆ T.sites, ∃ d : ℕ, d^2 ≤ 3*T.pins.card^3 ∧ E.card ≤ d+2*D*(1+(D+1)*(T.pins.card*2)) ∧
      (captured M J F G \ E).card^(scalePower k) ≤ (coefficient (formatBudget D) k C)^(scalePower k)*
        T.pins.card^(2*scalePower k-14) := by
  let U := Wall.ofMv F hF df; let W := Wall.ofMv G hG dg; let E := excluded J U W
  obtain ⟨sub,d,hd,bill⟩ := exclusion_bill J U W
  refine ⟨E,sub,d,hd,bill,?_⟩
  apply bill_power hk hn rate; intro r hr sz
  obtain ⟨l,g,hl,hg,H⟩ := first_jet_blocks T.pins (Nat.pow_pos hr) hr sz
  apply MateGate.amplify M (Nat.pow_pos hr) cap l g hl hg (captured M J F G \ E) (sdiff_subset.trans (filter_subset ..))
  intro c; apply H F G hF hG df dg M J rfl c _ (filter_subset ..) (fun _ hz ↦ (mem_filter.mp hz).2)

/-- No packet input at all in the client API. -/
theorem first_jet_power {D : ℕ} (M : Layout T) (J : Jet T) (hn : 0<T.pins.card) (F G : Input)
    (hF : F ≠ 0) (hG : G ≠ 0) (df : F.totalDegree ≤ D) (dg : G.totalDegree ≤ D) :
    ∃ E ⊆ T.sites, ∃ d : ℕ, d^2 ≤ 3*T.pins.card^3 ∧ E.card ≤ d+2*D*(1+(D+1)*(T.pins.card*2)) ∧
      (captured M J F G \ E).card^H ≤ (graphPrice (formatBudget D))^H*T.pins.card^(2*H-14) := by
  obtain ⟨N,cap,rate⟩ := static_seven T
  exact first_jet_power_of_cap k0_pos M J hn cap rate F G hF hG df dg

end
end StaticPayoff
