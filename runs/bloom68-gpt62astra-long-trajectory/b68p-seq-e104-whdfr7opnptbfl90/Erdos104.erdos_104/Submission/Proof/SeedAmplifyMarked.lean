import Submission.Proof.SeedAmplifyRational

/-! The unconditional matched-certificate amplifier (Mesoscopic Seed
Amplification §§2–3). There is no mate/chart assumption in `marked_powers`.
`Marked` is a layered combinatorial certificate, not a rational decoder. -/
namespace SeedAmplify
noncomputable section
open Finset MesoPack
open scoped Classical

inductive Marked (t : ℕ) (T : Table) (S : Finset ℂ) : ℕ → ℂ → Prop where
  | seed {l p} : p ∈ S → Marked t T S l p
  | marks {l p J} : J ⊆ star T p → J.card = t → (J : Set ℂ).PairwiseDisjoint (opp T.w p) →
      (∀ h ∈ J, ∀ y ∈ opp T.w p h, Marked t T S l y) → Marked t T S (l+1) p

theorem Marked.lift {t l : ℕ} {U T : Table} {S R : Finset ℂ} {p : ℂ} (a : Marked t U S l p)
    (s : Sub U T) (hs : S ⊆ R) : Marked t T R l p := by
  induction a with
  | seed h => exact .seed (hs h)
  | marks sub count dis _ ih => rw [s.wires] at dis ih; exact .marks (sub.trans (s.star _)) count dis ih

private theorem matching_in {T : Table} {p : ℂ} (L : Finset ℂ) (sub : L ⊆ star T p)
    (t : ℕ) (hl : 4*t ≤ L.card) : ∃ J ⊆ L, J.card = t ∧ (J : Set ℂ).PairwiseDisjoint (opp T.w p) := by
  induction t with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ t ih =>
    obtain ⟨J,hJ,eq,m⟩ := ih (by omega)
    let Z := J.biUnion (opp T.w p)
    have card : Z.card ≤ J.card*2 := card_biUnion_le_card_mul _ _ _ fun h hh => by
      rw [(ends_spec (sub (hJ hh))).2]; exact (card_insert_le ..).trans (by simp)
    have b := blocked L Z sub
    obtain ⟨h,hh,hd⟩ : ∃ h ∈ L, Disjoint (opp T.w p h) Z := by
      by_contra! no; rw [filter_eq_self.mpr no] at b; omega
    have dis (i : ℂ) (hi : i ∈ J) : Apart T.w p h i := hd.mono_right (subset_biUnion_of_mem _ hi)
    have fresh : h ∉ J := fun hh' => disjoint_left.mp (dis h hh') (mem_ends (sub hh)).1 (mem_ends (sub hh)).1
    exact ⟨insert h J,insert_subset hh hJ,by rw [card_insert_of_notMem fresh,eq],by rw [coe_insert]; exact m.insert fun i hi _ => dis i hi⟩

def slack (d : ℝ) (t : ℕ) := d/(16*((t:ℝ)+1))

/-- One asymmetric pair extraction followed by the wholly-known completion
round. This continuation form also applies when the children's outputs are
not seeds but have already cost l rounds. -/
theorem asymmetric {T : Table} {d a b B : ℝ} {k : ℕ} {F : Finset Table} (t : ℕ)
    (hd : 0 < d) (ha : 0 < a) (hB : 0 < B) (hk : 0 < k) (hn : 0 < vol T)
    (D : Dense T d) (P : T.Packs T.pins.card k a b B (d^2/128) F)
    (scale : 8*(t:ℝ) ≤ hitRate d a B*k) (large : 8*(t:ℝ) ≤ d*vol T) :
    ∃ H ⊆ F, ∃ R ⊆ T.pins, (H.card : ℝ) ≤ 1/(childRate d a B*slack d t) ∧
      (R.card : ℝ)*k ≤ t*(4/(hitRate d a B*slack d t)*vol T) ∧
      ∀ (S : Finset ℂ) (l : ℕ), (∀ y ∈ H.biUnion Table.pins ∪ R, Marked t T S l y) →
        ∀ p ∈ T.pins, Marked t T S (l+2) p := by
  have hu : 0 < hitRate d a B := by dsimp [hitRate]; positivity
  obtain ⟨H,hH,R,hR,E,hE,hc,rc,miss,cert⟩ := extract hd ha hB hk hn (show 0 < slack d t by dsimp [slack]; positivity)
    D P Table.pins (fun _ _ => by simp; positivity) T.pins Subset.rfl (star T) (fun _ _ => Subset.rfl)
    (fun p hp => by linarith only [D p hp,mul_pos hd hn]) t scale
  refine ⟨H,hH,R,hR,hc,rc,?_⟩
  intro S l known p hp
  have bulk (q : ℂ) (hq : q ∈ E) : Marked t T S (l+1) q := by
    obtain ⟨J,m⟩ := cert q hq
    have sub : J ⊆ star T q := m.sub.trans (filter_subset ..)
    apply Marked.marks sub m.count m.apart
    intro h hh y hy; rw [(ends_spec (sub hh)).2] at hy
    rcases mem_insert.mp hy with rfl | hy
    · exact known _ (mem_union_left _ (mem_filter.mp (m.sub hh)).2)
    · rw [mem_singleton.mp hy]; exact known _ (mem_union_right _ (m.paid h hh))
  have eq : ((T.pins \ E).card : ℝ) + E.card = vol T := by exact_mod_cast card_sdiff_add_card_eq_card hE
  have slack_eq : ((t:ℝ)+1)*(slack d t*vol T) = d*vol T/16 := by
    have ht : (t:ℝ)+1 ≠ 0 := by positivity
    dsimp [slack]; field_simp
  rw [slack_eq] at miss
  have loss : ((star T p).card : ℝ) ≤ (available T p E).card + 2*((T.pins \ E).card : ℝ) := by exact_mod_cast available_loss T p E
  have suff : 4*t ≤ (available T p E).card := by
    exact_mod_cast (by linarith only [large,D p hp,eq,miss,loss] : 4*(t:ℝ) ≤ (available T p E).card)
  obtain ⟨J,hJ,count,dis⟩ := matching_in _ (filter_subset (fun h => opp T.w p h ⊆ E) (star T p)) t suff
  exact .marks (hJ.trans (filter_subset ..)) count dis (fun h hh y hy => bulk y ((mem_filter.mp (hJ hh)).2 hy))

def marked (t : ℕ) : Scheme := fun _ T l S => ∀ p ∈ T.pins, Marked t T S l p

theorem marked_scales (t : ℕ) : TwoScale (marked t) := by
  intro d hd; obtain ⟨a,ha,b,hb,B,hB,k₀,pack⟩ := MesoPack.packing (d^2/128) (by positivity)
  let u := hitRate d a B
  have hu : 0 < u := by dsimp [u,hitRate]; positivity
  have hδ : 0 < slack d t := by dsimp [slack]; positivity
  have hρ : 0 < childRate d a B := by dsimp [childRate]; positivity
  let K := k₀+⌈8*(t:ℝ)/u⌉₊+⌈8*(t:ℝ)/d⌉₊
  let A := 1/(childRate d a B*slack d t)
  let V := t*(4/(u*slack d t))
  refine ⟨b/B,div_pos hb hB,B,hB,A,by dsimp [A]; positivity,V,by dsimp [V]; positivity,K,?_⟩
  intro T k l s hk hK half hs D rec
  have kn := half.trans (Nat.div_le_self ..); dsimp only [K] at hK
  have big {x : ℝ} (h : ⌈x⌉₊ ≤ k) : x ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  have kd : 8*(t:ℝ) ≤ d*k := by linarith only [(div_le_iff₀ hd).mp (big (show ⌈8*(t:ℝ)/d⌉₊ ≤ k by omega))]
  have ku : 8*(t:ℝ) ≤ u*k := by linarith only [(div_le_iff₀ hu).mp (big (show ⌈8*(t:ℝ)/u⌉₊ ≤ k by omega))]
  obtain ⟨F,P⟩ := pack T _ k le_rfl (by omega) half
  obtain ⟨H,hH,R,hR,hc,rc,amp⟩ := asymmetric t hd ha hB hk (Nat.cast_pos.mpr (hk.trans_le kn)) D P ku
    (kd.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr kn) hd.le))
  choose! U sub cost run using fun U (hU : U ∈ H) => rec U (P.pins_le U (hH hU)) (packed_dense P hb hB (hH hU))
  let S := H.biUnion U ∪ R
  refine ⟨S,union_subset (biUnion_subset.mpr fun x hx => (sub x hx).trans (P.pins_subset x (hH hx))) hR,?_,?_⟩
  · have c := H.sum_le_card_nsmul _ _ cost; rw [nsmul_eq_mul] at c
    have z : ((H.biUnion U).card : ℝ) ≤ ∑ x ∈ H, ((U x).card : ℝ) := by exact_mod_cast card_biUnion_le (s := H) (t := U)
    have v : (R.card : ℝ)*k ≤ V*vol T := by dsimp [V,u]; linarith only [rc]
    have cs : (S.card : ℝ) ≤ (H.biUnion U).card + (R.card : ℝ) := by exact_mod_cast card_union_le (H.biUnion U) R
    rw [← mul_div_assoc]; exact cs.trans (add_le_add ((z.trans c).trans (mul_le_mul_of_nonneg_right hc hs)) ((le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr v))
  · apply amp; intro y hy; rcases mem_union.mp hy with h | h
    · obtain ⟨x,hx,hy⟩ := mem_biUnion.mp h
      exact (run x hx y hy).lift ⟨P.pins_subset x (hH hx),P.sites_subset x (hH hx),P.inherited x (hH hx)⟩
        ((subset_biUnion_of_mem U hx).trans subset_union_left)
    · exact .seed (mem_union_right _ h)

/-- Unconditional, all pins, arbitrary fixed matching demand and exponent. -/
theorem marked_powers (t r : ℕ) (d : ℝ) (hd : 0 < d) : ∃ C ≥ (0:ℝ), ∀ (T : Table) (m : ℕ),
    0 < m → T.pins.card ≤ m^(r+1) → Dense T d → Budget (marked t) d T (2*r) (C*m) :=
  iterate_scale _ (fun _ _ _ _ hp => .seed hp) (marked_scales t) r d hd

end
end SeedAmplify
