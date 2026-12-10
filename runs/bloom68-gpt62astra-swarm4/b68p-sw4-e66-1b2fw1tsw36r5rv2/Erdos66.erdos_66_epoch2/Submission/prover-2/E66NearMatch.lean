import Submission.E66NearClass
import Submission.E66NearMetaTime
import Submission.E66LayoutRound

/-!
# Matching of the guarded two-sided integer representations

An equality of **one** endpoint's key propagates along the original physical slots.
The other endpoint, even in another era and at a different tag precision, is recovered
using the true top carry and the bottom pad. No equal partner keys, partner macro, or
independence assumptions.
-/
noncomputable section
namespace E66NearKey
open E66Layout E66NearMeta E66NearRow E66Time E66Certificate Finset Filter
open scoped E66NearRow

variable {P : SitePlan} {τ : Shift} {s t n a b c d : ℕ}

theorem site_ext (hR : (P.layout s).Regular) (hidx : P.idx s a=P.idx s c)
    (read : ∀ e∈(P.layout s).links, e.xs.value a=e.xs.value c ∧ e.ys.value a=e.ys.value c) : a=c := by
  let L := P.layout s
  have all : CoveredBy L.slots ⟨0, 2 * L.half⟩ := by
    intro j hj
    obtain ⟨u,⟨hu,h⟩,_⟩ := hR.slots_tiling.2 j (Nat.zero_le _) (by simpa [Slot.stop] using hj.2)
    exact ⟨u,hu,h⟩
  have rem : a%L.period = c%L.period := by
    apply (show (Slot.mk 0 (2*L.half)).value a = (Slot.mk 0 (2*L.half)).value c → _ by
      simp [Slot.value, Slot.radix, Layout.period])
    apply value_eq_of_covered all
    intro v hv
    rcases mem_union.mp hv with hv|hv <;> obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    exacts [(read e he).1, (read e he).2]
  change a/L.period = c/L.period at hidx
  rw [← Nat.mod_add_div a L.period, ← Nat.mod_add_div c L.period, rem,hidx]

/-- For two actual decompositions of one target, a guarded first end is unique among
all carrier sites with this key once the partner era has been determined. -/
theorem eq_of_guarded_key (hab : a+b=n) (hcd : c+d=n) (hk : P.key a=P.key c)
    (fr : Frame P (P.era a) (P.era b)) (hs : 0<P.tagMod (P.era a))
    (hgood : Side P n a b) (partner : P.era b=P.era d)
    (ha : a∈P.carrier τ) (hb : b∈P.carrier τ) (hc : c∈P.carrier τ) (hd : d∈P.carrier τ) : a=c := by
  let L := P.era a
  let R := P.era b
  have same := (SitePlan.keyAt_info hk).1
  change P.era a=P.era c at same
  have key : P.keyAt L a = P.keyAt L c := by simpa only [SitePlan.key, ←same] using hk
  have okc : P.allowedAt τ L c := by change P.allowedAt τ (P.era c) c at hc; simpa only [L,same] using hc
  have okd : P.allowedAt τ R d := by change P.allowedAt τ (P.era d) d at hd; simpa only [R,partner] using hd
  have hcar := carries_of_keyAt hab hcd key fr.regular hgood.1
  have hj := partner_tag_of_bottom hab hcd key fr.bottom.choose_spec
  apply site_ext fr.regular (SitePlan.keyAt_info key).2.1
  intro e he
  by_cases hr : Raw P L e
  · exact ⟨value_eq_of_covered hr.1 (readouts_of_keyAt_eq key).extra,
      value_eq_of_covered hr.2 (readouts_of_keyAt_eq key).extra⟩
  have he' : e∈protect P L := mem_protect.mpr ⟨he,hr⟩
  obtain ⟨h₁,h₂⟩ := fr.unshifted hs he' ha hb
  obtain ⟨h₃,h₄⟩ := fr.unshifted hs he' okc okd
  have px := pose_of_keyAt hab hcd key hcar (mem_union_left _ (mem_image_of_mem Link.xs he))
  have py := pose_of_keyAt hab hcd key hcar (mem_union_right _ (mem_image_of_mem Link.ys he))
  exact eq_values_of_keyAt hab hcd h₁ h₂ h₃ h₄ key hj px py (hgood.2 e he')

/-- On the real calendar all potentially separating cuts are on the own macro grid for
an endpoint from either of the two adjacent eras in the dyadic menu. -/
theorem eq_of_near_key {C : Calendar} {w : ℕ → ℕ} (g : C.Geometry w)
    (era : P.era=C.era) (period : ∀ i, (P.layout i).period=C.Q i) {k lo : ℕ}
    (menu : ∀ x, lo≤x → x<2^(k+1) → C.era x ≤ C.era lo+1)
    (hab : a+b=n) (hcd : c+d=n) (hk : P.key a=P.key c)
    (fr : Frame P (P.era a) (P.era b)) (hs : 0 < P.tagMod (P.era a))
    (hgood : Side P n a b) (ahl : lo≤a) (ahh : a<2^(k+1)) (bhl : lo≤b) (dhl : lo≤d)
    (ha : a∈P.carrier τ) (hb : b∈P.carrier τ) (hc : c∈P.carrier τ) (hd : d∈P.carrier τ) : a=c := by
  have htop := (carries_of_keyAt hab hcd hk fr.regular hgood.1).top
  have he := time_partner_era_of_top g era (period (P.era a)) hab hcd hk htop
    (show P.era a ≤ C.era lo+1 by rw [era]; exact menu _ ahl ahh) bhl dhl
  exact eq_of_guarded_key hab hcd hk fr hs hgood he ha hb hc hd

/-- Lifting a deterministic one-end uniqueness argument to literal disjoint coin supports.
No strict order on the numeric keys is used, only the original ordering `a < n-a`. -/
theorem match_of_key_unique {S : Finset ℕ} (pool : S⊆(P.host τ).pool n)
    (unique : ∀ a∈S, ∀ c∈S, ∀ i∈({a,n-a}:Finset ℕ), ∀ j∈({c,n-c}:Finset ℕ), P.key i=P.key j → i=j) :
    (S:Set ℕ).PairwiseDisjoint ((P.host τ).support n) := by
  classical
  intro a ha c hc hne
  have spec {i} (hi : i∈S) : i < n-i ∧ i≤n := by
    obtain ⟨hr,ho,_⟩ := mem_filter.mp (pool hi); have := mem_range.mp hr
    exact ⟨ho,by omega⟩
  obtain ⟨haord,hale⟩ := spec ha
  obtain ⟨hcord,hcle⟩ := spec hc
  by_contra hn
  obtain ⟨l,hl,hl'⟩ := Finset.not_disjoint_iff.mp hn
  change l∈({P.key a,P.key (n-a)} : Finset ℕ) at hl
  change l∈({P.key c,P.key (n-c)} : Finset ℕ) at hl'
  have pick {x} (h : l∈({P.key x,P.key (n-x)}:Finset ℕ)) : ∃ y∈({x,n-x}:Finset ℕ), P.key y=l := by
    rcases (show l=P.key x ∨ l=P.key (n-x) by simpa using h) with h|h
    · exact ⟨_,mem_insert_self ..,h.symm⟩
    · exact ⟨_,mem_insert_of_mem (mem_singleton_self _),h.symm⟩
  obtain ⟨i,hi,ki⟩ := pick hl
  obtain ⟨j,hj,kj⟩ := pick hl'
  have := unique a ha c hc i hi j hj (ki.trans kj.symm)
  simp only [mem_insert,mem_singleton] at hi hj
  omega

/-- Actual smooth pairs on any subclip of the near range, arbitrary fixed shift table.
The input menu only localizes physical eras; all key uniqueness is proved above. -/
theorem match_mainClip {C : Calendar} {w : ℕ → ℕ} (g : C.Geometry w)
    (era : P.era=C.era) (period : ∀ i, (P.layout i).period=C.Q i) {k lo : ℕ}
    (menu : ∀ x, lo≤x → x<2^(k+1) → C.era x ≤ C.era lo+1)
    (fr : ∀ x y, lo≤x → x<2^(k+1) → lo≤y → y<2^(k+1) → Frame P (P.era x) (P.era y))
    (pos : ∀ s, 0<P.tagMod s) {S : Finset ℕ}
    (near : ∀ a∈S, lo≤a) (hn : n<2^(k+1)) :
    ((mainClip P n S ∩ (P.host τ).pool n : Finset ℕ) : Set ℕ).PairwiseDisjoint ((P.host τ).support n) := by
  classical
  apply match_of_key_unique inter_subset_right
  intro a ha c hc i hi j hj hk
  have ends {x y} (hx : x∈mainClip P n S ∩ (P.host τ).pool n) (hy : y∈({x,n-x}:Finset ℕ)) :
      y≤n ∧ lo≤y ∧ lo≤n-y ∧ Side P n y (n-y) ∧ y∈P.carrier τ ∧ (n-y)∈P.carrier τ := by
    obtain ⟨⟨hxS,hg,hg'⟩,hxpool⟩ := (mem_inter.mp hx).imp_left mem_mainClip.mp
    obtain ⟨hr,hor,h₁,h₂⟩ := mem_filter.mp hxpool
    have := mem_range.mp hr; have := near x hxS
    have he : n-(n-x) = x := by omega
    rcases mem_insert.mp hy with rfl|h
    · exact ⟨by omega,by omega,by omega,hg,h₁,h₂⟩
    · obtain rfl := mem_singleton.mp h; rw [he]; exact ⟨by omega,by omega,by omega,hg',h₂,h₁⟩
  obtain ⟨ile,ilo,ilo',Hg,pass,pass'⟩ := ends ha hi
  obtain ⟨jle,_,jlo',_,passj,passj'⟩ := ends hc hj
  apply eq_of_near_key g era period menu (show i+(n-i)=n by omega) (show j+(n-j)=n by omega) hk
    (fr _ _ ilo (by omega) ilo' (by omega)) (pos _) Hg ilo (by omega) ilo' jlo' pass pass' passj passj'
end E66NearKey
