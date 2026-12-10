import Submission.Proof.PlaceOrderFork
import Submission.Proof.PlaceOrderLevel
/-! # Transverse tied lows at unrestricted levels -/
namespace PlaceOrder
noncomputable section
open SecantZoom Finset Audit104.Height.Valuation
open scoped Classical WithZero
universe u
variable {K : Type u} [Field K] {T : Table} {C : Clock K} {B : Bars (K:=K) T}
set_option backward.isDefEq.respectTransparency false

def Tied (B : Bars (K:=K) T) (C : Clock K) := ∀ h∈T.sites, B.order C h 0=B.order C h 1 ∧ B.order C h 1<B.order C h 2 ∧
  Transverse C ((B.site h).1-(B.pin (T.w h 0)).1) ((B.site h).1-(B.pin (T.w h 1)).1)

theorem Tied.level (H : Tied B C) {S} (hs : S⊆T.sites) {r} (eq : ∀ h∈S, B.order C h 1=r) : Level (B.cut S hs) C true r :=
  ⟨fun h hh => ((H h (hs hh)).1.trans (eq h hh)),eq,fun h hh => (eq h hh) ▸ (H h (hs hh)).2.1,fun _ h hh => (H h (hs hh)).2.2⟩

theorem Tied.pair_order (H : Tied B C) {h} (hh : h∈T.sites) {i j : Fin 3} (ij : i≠j) : C.ord ((B.pin (T.w h i)).1-(B.pin (T.w h j)).1)=B.order C h 1 := by
  let S : Finset ℂ := {h}; have hs : S ⊆ T.sites := singleton_subset_iff.mpr hh
  have L := H.level hs (fun g hg => congrArg (fun z => B.order C z 1) (mem_singleton.mp hg))
  exact L.three_children (show h∈S from mem_singleton_self _) ij

/-- The initial three-child geometry supplies the actual fork witness family.
An anchor in the ball can be in at most one of the three open children. -/
def Tied.fork (H : Tied B C) : Fork T (fun h => B.order C h 1) := by
  let D := clockGauge C; let c h := B.order C h 1; let P p := (B.pin p).1; let v h i := P (T.w h i)
  let balls h := T.pins.filter (fun p => D.Near (c h) (P p-v h 0))
  have sep {h} (hh : h∈T.sites) {i j : Fin 3} (ne : i≠j) : D.At (c h) (v h i-v h j) := by
    change D.At (B.order C h 1) _; rw [← H.pair_order hh ne]; exact clock_at C _ (sub_ne_zero.mpr (B.px.ne (T.pin_mem h hh i) (T.pin_mem h hh j) ((T.distinct h hh).ne ne)))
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

def TiedAt (T : Table) := ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k) (B : Bars (K:=K) T), Tied B C

theorem tied_law (chart : Chart) : Law TiedAt.{u} := by
  intro ε he; obtain ⟨L,hL,menus⟩ := fork_menu (ε:=ε/2) (half_pos he)
  let η := ε/(2*(L+1)); have hp : 0<η := by dsimp [η]; positivity
  obtain ⟨K₀,hK,cap⟩ := prescribed.{u} chart η hp
  refine ⟨L*K₀,by positivity,fun T ⟨K,inst,C,cz,B,H⟩ => ?_⟩
  let c h := B.order C h 1; obtain ⟨U,hu,off⟩ := menus H.fork
  let S := T.sites.filter (fun h => c h∈U); have toU : Set.MapsTo c S U := fun h hh => (mem_filter.mp hh).2
  have cell (r : ℤ) : ((S.filter (fun h => c h=r)).card:ℝ) ≤ η*(size T)^2+K₀ := by
    let F := S.filter (fun h => c h=r); have hs : F⊆T.sites := (filter_subset ..).trans (filter_subset ..)
    have L := H.level hs (fun h hh => (mem_filter.mp hh).2)
    have b := cap (T.restrict F hs) ⟨K,inst,C,cz,_,_,r,L⟩
    exact b.trans (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (T.used_subset hs))) 2) hp.le) _)
  have inside : (S.card:ℝ) ≤ L*(η*(size T)^2+K₀) := by
    rw [card_eq_sum_card_fiberwise toU,Nat.cast_sum]; exact (sum_le_sum (fun r (_:r∈U) => cell r)).trans (by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hu (by positivity))
  have eq : (S.card:ℝ)+((T.sites.filter (fun h => c h∉U)).card:ℝ)=mass T := by exact_mod_cast card_filter_add_card_filter_not (s:=T.sites) (fun h => c h∈U)
  have ηeq : η*(2*(L+1))=ε := div_mul_cancel₀ _ (by positivity)
  nlinarith only [inside,eq,off,mul_le_mul_of_nonneg_right (show L*η≤ε/2 by linarith) (sq_nonneg (size T))]
end
end PlaceOrder
