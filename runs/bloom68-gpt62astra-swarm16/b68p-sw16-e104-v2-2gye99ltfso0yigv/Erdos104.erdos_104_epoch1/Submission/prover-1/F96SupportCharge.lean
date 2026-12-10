import Submission.F96SupportCore

/-!
# A polynomial sparsity threshold from one more supported role

This is the finite charge for either step `3 → 2` or `2 → 1`. `SweepLaw` is the
all-scale wall theorem for the marked stars at inverse density `j`; its small-scale
branch is allowed. No local moment, exceptional-label, rich-row, alternate fiber
or global hit estimate is an input to the cutoff.
-/

noncomputable section
namespace Erdos104.F96SupportLift
open F96Cleanup F96Cleanup.Stars F96BadLabels F96KST F96Packet F96WallPower PinTable Finset
open Classical in
attribute [local instance] propDecidable

variable {E ι : Type*} {D : Stars E} {K : ι → Set ℂ}

def supportWidth (h : ℕ) : ℕ := 17*h+12

private theorem rich_mono {H R : Finset E} {W : Finset ℂ} {s : ℕ} (sub : R ⊆ H)
    (rich : RichRow (D.restrict R) s W) : RichRow (D.restrict H) s W := by
  have inc := (D.restrict H).goodEdges_restrict_subset sub
  obtain ⟨r,hr,P,hPW,hP,h⟩ := rich
  exact ⟨r,image_subset_image inc hr,P,hPW,hP,fun p hp => inc (h p hp)⟩

theorem packet_rich {C h d L k s : ℕ} {H : Finset E} (sub : H ⊆ D.es)
    (G : D.Certified) (menu : CircleMenu D d) (cover : Cover D K) (law : Next D K C h)
    (hL : 202 ≤ L) (hC : C ≤ L) (hd : 2*d ≤ L) (hs : s ≤ L)
    (hk : k = L^(supportWidth h)) {W : Finset ℂ} (width : W.card ≤ k) (pins : H.image D.b ⊆ W)
    (ha : (H.image D.a).card ≤ L*k) (hc : (H.image D.c).card ≤ L*k)
    (mass : 2*k^2 ≤ L*H.card) : RichRow (D.restrict H) s W := by
  classical
  let u := L^(17*h+1)
  let t := u*L
  let N := L*k
  let J := L^16
  have hLp : 0 < L := by omega
  have hu : 0 < u := pow_pos hLp _
  have ht : L ≤ t := Nat.le_mul_of_pos_left _ hu
  have hJ : 0 < J := pow_pos hLp _
  have hkt : k = t*L^10 := by simpa only [t,u,←pow_succ,←pow_add,supportWidth] using hk
  have hN : N = u*L^12 := by dsimp [N]; rw [hkt]; dsimp [t]; ring
  have HJ : J+1 ≤ L^17 := calc
    _ ≤ J+J := Nat.add_le_add_left hJ _
    _ = J*2 := by ring
    _ ≤ J*L := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ ..).symm
  have scale : C*(J+1)^h ≤ N := calc
    _ ≤ L*(L^17)^h := Nat.mul_le_mul hC (Nat.pow_le_pow_left HJ _)
    _ = u := by dsimp [u]; rw [pow_succ L (17*h),pow_mul]; ring
    _ ≤ N := hN ▸ Nat.le_mul_of_pos_right _ (pow_pos hLp _)
  have hb := (card_le_card pins).trans (width.trans (Nat.le_mul_of_pos_left _ hLp))
  obtain ⟨R,sR,pay,thin⟩ := law.peel (u := u) sub hJ scale ha hb hc
  have div : (H.image D.a).card/(u+1) ≤ L^12 := Nat.div_le_of_le_mul <|
    ha.trans (hN.le.trans (Nat.mul_le_mul_right _ (Nat.le_succ u)))
  have cost : L*((H.image D.a).card/(u+1)*(N^2/J)) ≤ k^2 := by
    apply Nat.le_of_mul_le_mul_left (c := J) _ hJ
    calc
      _ ≤ J*(L*(L^12*(N^2/J))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ div))
      _ = (L*L^12)*(J*(N^2/J)) := by ring
      _ ≤ (L*L^12)*N^2 := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
      _ = L^15*k^2 := by dsimp [N]; ring
      _ ≤ J*k^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hLp (by decide : 15 ≤ 16))
  have leftMass : k^2 ≤ L*R.card := by
    have hp := Nat.mul_le_mul_left L pay
    rw [Nat.mul_add] at hp
    omega
  have lowcut : 2*u+4 ≤ t := calc
    _ ≤ u*6 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have sD := sR.trans sub
  have clean : (D.restrict R).exceptional t = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact (mem_filter.mp hz).2 fun x hx => (low_of_thin G cover sD thin z x hx).trans lowcut
  have lim (f : E → ℂ) := card_le_card (image_subset_image (f := f) sR)
  apply rich_mono sR
  apply richRow_of_moment _ ((image_subset_image sR).trans pins)
  exact moment_of_quota (G.restrict sD) ((menu.loads G).restrict sD) hL hkt ht
    (hd.trans ht) (hs.trans ht) leftMass ((lim _).trans ha) ((lim _).trans hc) (by simp [clean])

theorem sweep_charge {n L k s T : ℕ} (S : Sweep D.es D.a D.b D.c n L k)
    (cap : CommonCap D s T) (ab : ABCap D)
    (hit : ∀ H ∈ S.packets, ∃ W ∈ S.menu, (H ∩ Hit D s W).Nonempty) :
    n ≤ 2*T*L^2*k^(3*s+2) := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  have overlap : ∀ e ∈ D.es, (S.packets.filter (fun H => e ∈ H)).card ≤ 1 := by
    intro e _
    apply card_le_one.mpr
    intro H h H' h'
    exact by_contra fun ne => disjoint_left.mp (S.separate H (mem_filter.mp h).1 H' (mem_filter.mp h').1 ne)
      (mem_filter.mp h).2 (mem_filter.mp h').2
  have count := packet_count_le D S.packets id S.menu cap ab hit overlap
  simp only [one_mul] at count
  have total : (∑ W ∈ S.menu, W.card^(3*s)) ≤ L*n*k^(3*s) :=
    (sum_le_card_nsmul _ _ _ fun W hW => Nat.pow_le_pow_left (S.width W hW) _).trans
      (Nat.mul_le_mul_right _ S.menu_size)
  apply Nat.le_of_mul_le_mul_left (c := n) _ (Nat.pos_of_ne_zero hn)
  calc
    n*n = n^2 := (sq n).symm
    _ ≤ _ := S.many
    _ ≤ L*k^2*(2*T*(L*n*k^(3*s))) := Nat.mul_le_mul_left _ (count.trans (Nat.mul_le_mul_left _ total))
    _ = _ := by rw [pow_add k (3*s) 2]; ring

def cutoffExp (h s : ℕ) : ℕ := 5+supportWidth h*(3*s+2)

theorem bound_at {C h d n l L s T : ℕ} (G : D.Certified) (menu : CircleMenu D d)
    (cover : Cover D K) (law : Next D K C h) (cert : Certificate s T) (hL : 202 ≤ L)
    (hl : 2*l ≤ L) (hC : C ≤ L) (hd : 2*d ≤ L) (hs : arity s T d ≤ L) (hT : T ≤ L^2)
    (sweep : ∀ k, 2 ≤ k → k ≤ n → Nonempty (Sweep D.es D.a D.b D.c n l k)) :
    n ≤ L^(cutoffExp h (arity s T d)) := by
  let r := arity s T d
  let k := L^(supportWidth h)
  have hLp : 0 < L := by omega
  have hkl : L ≤ k := Nat.le_self_pow (by unfold supportWidth; omega) _
  by_cases hn : k ≤ n
  · obtain ⟨S⟩ := sweep k (by omega) hn
    have le : l ≤ L := by omega
    have ab : ABCap D := fun x y => ((Actual.of_certified G).pair_caps x y).1
    have hit : ∀ H ∈ S.packets, ∃ W ∈ S.menu, (H ∩ Hit D r W).Nonempty := by
      intro H hH
      obtain ⟨W,hW,pins⟩ := S.pins H hH
      have sH := S.inside H hH
      have mass : 2*k^2 ≤ L*H.card := (Nat.mul_le_mul_left _ (S.mass H hH)).trans
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hl)
      have rich := packet_rich sH G menu cover law hL hC hd hs rfl (S.width W hW) pins
        ((S.free₁ H hH).trans (Nat.mul_le_mul_right _ le)) ((S.free₂ H hH).trans (Nat.mul_le_mul_right _ le)) mass
      exact ⟨W,hW,hit_of_richRow D sH (Nat.succ_pos _) rich⟩
    have bound := sweep_charge (S.weaken Subset.rfl le) (menu.commonCap G cert) ab hit
    change n ≤ 2*T*L^2*k^(3*r+2) at bound
    calc
      n ≤ _ := bound
      _ ≤ (L*L^2)*L^2*k^(3*r+2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (show 2 ≤ L by omega) hT))
      _ = L^(cutoffExp h r) := by dsimp [cutoffExp,k]; rw [pow_add L 5, pow_mul]; ring
  · apply (le_of_lt (not_le.mp hn)).trans (Nat.pow_le_pow_right hLp ?_)
    exact (Nat.le_mul_of_pos_right (supportWidth h) (by omega : 0 < 3*arity s T d+2)).trans (Nat.le_add_left ..)

theorem polynomial_cutoff (d h g : ℕ) : ∃ p : ℕ, ∀ A C : ℕ, ∃ A₀ : ℕ,
    ∀ {E ι : Type*} (D : Stars E) (K : ι → Set ℂ) (n j : ℕ), D.Certified → CircleMenu D d →
    Cover D K → Next D K C h → SweepLaw D n j A g → n ≤ A₀*(j+1)^p := by
  obtain ⟨s,T,cert⟩ := exists_certificate
  let r := arity s T d
  let e := cutoffExp h r
  let p := g*(e+1)
  refine ⟨p,fun A C => ?_⟩
  let b := 202+2*A+C+2*d+r+T
  refine ⟨max A (b^e),fun D K n j G menu cover law sweep => ?_⟩
  have jp : 0 < j+1 := Nat.succ_pos j
  have gp : g ≤ p := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rcases sweep with small | large
  · exact small.trans (Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_right jp gp))
  · let L := b*(j+1)^g
    have hb : b ≤ L := Nat.le_mul_of_pos_right _ (pow_pos jp _)
    have pad : 2*(A*(j+1)^g) ≤ L := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by dsimp [b]; omega)
    have cut := bound_at G menu cover law cert (by dsimp [b] at hb; omega : 202 ≤ L) pad
      (by dsimp [b] at hb; omega) (by dsimp [b] at hb; omega) (by change r ≤ L; dsimp [b] at hb; omega)
      ((show T ≤ L by dsimp [b] at hb; omega).trans (Nat.le_self_pow (by decide) _)) large
    calc
      n ≤ L^e := cut
      _ = b^e*(j+1)^(g*e) := by simp only [L,mul_pow,pow_mul]
      _ ≤ _ := Nat.mul_le_mul (le_max_right ..) (Nat.pow_le_pow_right jp (by dsimp [p]; rw [Nat.mul_succ]; omega))

theorem sparsity (d h g : ℕ) : ∃ p : ℕ, ∀ A C : ℕ, ∃ B : ℕ,
    ∀ {E ι : Type*} (D : Stars E) (K : ι → Set ℂ) (n j : ℕ), D.Certified → CircleMenu D d →
    Cover D K → Next D K C h → (n^2 ≤ j*D.es.card → SweepLaw D n j A g) →
    B*(j+1)^p ≤ n → j*D.es.card ≤ n^2 := by
  obtain ⟨p,hp⟩ := polynomial_cutoff d h g
  refine ⟨p,fun A C => ?_⟩
  obtain ⟨B,hB⟩ := hp A C
  refine ⟨B+1,fun D K n j G menu cover law sweep hn => ?_⟩
  by_contra! big
  have cap := hB D K n j G menu cover law (sweep big.le)
  exact (hn.trans cap).not_gt ((Nat.mul_lt_mul_right (Nat.pow_pos (Nat.succ_pos j))).2 (Nat.lt_succ_self B))

end Erdos104.F96SupportLift
end
