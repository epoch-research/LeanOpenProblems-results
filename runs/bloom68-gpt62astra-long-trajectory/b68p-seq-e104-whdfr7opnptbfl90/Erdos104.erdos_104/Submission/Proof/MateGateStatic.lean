import Submission.Proof.PacketBlockPower
import Submission.Proof.SeedAmplifyTable

/-! Static seven-packet amplification. A packet edge consists of seven actual,
site-disjoint nominations with the same physical pivot. Layouts only order a
site's existing three witnesses. No motion, even infinitesimal, is supplied. -/
namespace MateGate
noncomputable section
open MesoPack SeedAmplify Finset Audit104.PairRoots
open scoped Classical
abbrev Edge := PacketBlock.Seven.Edge

/-- The simple graph input on a physical table. Vertices are ordered tuples
of points (not copies); all 7 |E| site witnesses are globally distinct. -/
def PacketCap (T : Table) (N : ℕ) : Prop := ∀ E : Finset Edge,
  (E.image Prod.fst).card ≤ T.pins.card → (E.image Prod.snd).card ≤ T.pins.card →
  ∀ (c : E → ℂ) (h : E → Fin 7 → ℂ), Function.Injective (fun u : E × Fin 7 => h u.1 u.2) →
  (∀ e : E, Function.Injective e.val.1 ∧ Function.Injective e.val.2) →
  (∀ e i, h e i ∈ T.sites ∧ T.key (h e i) = {c e,e.val.1 i,e.val.2 i}) → E.card ≤ N

/-- Uniform in the physical table, hence applicable to a restriction at its own size. -/
def PacketPower (k C : ℕ) := ∀ T : Table, ∃ N, PacketCap T N ∧ N^k ≤ C*T.pins.card^(2*k-1)

/-- Bundled client form, for a seven-incidence theorem stated directly as a
power on EACH simple graph, with no preselected integer cap. -/
structure Packet (T : Table) (E : Finset Edge) where
  left : (E.image Prod.fst).card ≤ T.pins.card
  right : (E.image Prod.snd).card ≤ T.pins.card
  pivot : E → ℂ
  site : E → Fin 7 → ℂ
  global : Function.Injective (fun u : E × Fin 7 => site u.1 u.2)
  matching : ∀ e : E, Function.Injective e.val.1 ∧ Function.Injective e.val.2
  marked : ∀ e i, site e i ∈ T.sites ∧ T.key (site e i) = {pivot e,e.val.1 i,e.val.2 i}

theorem packetPower_iff {k C : ℕ} (hk : 0<k) : PacketPower k C ↔ ∀ (T : Table) (E : Finset Edge),
    Packet T E → E.card^k ≤ C*T.pins.card^(2*k-1) := by
  constructor
  · intro power T E g; obtain ⟨N,h,rate⟩ := power T
    exact (Nat.pow_le_pow_left (h E g.left g.right g.pivot g.site g.global g.matching g.marked) _).trans rate
  · intro h T
    let B := (range (T.sites.card+1)).filter fun n => n^k ≤ C*T.pins.card^(2*k-1)
    have ne : B.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [zero_pow hk.ne']⟩⟩
    refine ⟨B.max' ne,?_,(mem_filter.mp (B.max'_mem ne)).2⟩
    intro E l r c w g m s; apply le_max'; apply mem_filter.mpr
    have size : E.card ≤ T.sites.card := by
      simpa using card_le_card_of_injOn (s := (univ : Finset E)) (t := T.sites) (fun e => w e 0)
        (fun e _ => (s e 0).1) (fun a _ b _ eq => congrArg Prod.fst (g (a₁ := (a,0)) (a₂ := (b,0)) eq))
    exact ⟨mem_range.mpr (by omega),h T E ⟨l,r,c,w,g,m,s⟩⟩

structure Layout (T : Table) where
  pivot : ℂ → ℂ
  left : ℂ → ℂ
  right : ℂ → ℂ
  key_eq : ∀ z ∈ T.sites, T.key z = {pivot z,left z,right z}
  distinct : ∀ z ∈ T.sites, pivot z ≠ left z ∧ pivot z ≠ right z ∧ left z ≠ right z

variable {T : Table}

def ofPivot (c : ℂ → ℂ) (hc : ∀ z ∈ T.sites, c z ∈ T.key z) : Layout T where
  pivot := c
  left z := (ends T.w (c z) z).1
  right z := (ends T.w (c z) z).2
  key_eq z hz := by
    have h : z ∈ star T (c z) := mem_filter.mpr ⟨hz,hc _ hz⟩
    rw [← (ends_spec h).2]; exact (insert_erase (hc _ hz)).symm
  distinct z hz := by
    have h : z ∈ star T (c z) := mem_filter.mpr ⟨hz,hc _ hz⟩
    exact ⟨(mem_erase.mp (mem_ends h).1).1.symm,(mem_erase.mp (mem_ends h).2).1.symm,(ends_spec h).1⟩

namespace Layout
variable (M : Layout T)
private theorem keys (z : ℂ) (hz : z ∈ T.sites) : M.pivot z ∈ T.key z ∧ M.left z ∈ T.key z ∧ M.right z ∈ T.key z := by
  rw [M.key_eq z hz]; simp

theorem labels (z : ℂ) (hz : z ∈ T.sites) : M.pivot z ∈ T.pins ∧ M.left z ∈ T.pins ∧ M.right z ∈ T.pins := by
  obtain ⟨a,b,c⟩ := M.keys z hz; exact ⟨T.key_mem hz a,T.key_mem hz b,T.key_mem hz c⟩

theorem units (z : ℂ) (hz : z ∈ T.sites) : ‖M.pivot z-z‖=1 ∧ ‖M.left z-z‖=1 ∧ ‖M.right z-z‖=1 := by
  obtain ⟨a,b,c⟩ := M.keys z hz
  simpa only [← dist_eq_norm,dist_comm _ z] using And.intro (T.dist_of_key hz a) ⟨T.dist_of_key hz b,T.dist_of_key hz c⟩
end Layout

/- The two table-dependent steps of PacketBlock.Seven. The greedy matching,
local numbering, two-circle bound and subsequent plane blocking are reused. -/
open PacketBlock.Seven (Tuple greedy two_sites local_numbers)
variable {I : Type*} [Fintype I]

theorem synchronized (M : Layout T) {N : ℕ} (cap : PacketCap T N) (t : I → Fin 7 → ℂ)
    (hm : ∀ i j, t i j ∈ T.sites) (global : Function.Injective (fun p : I × Fin 7 => t p.1 p.2))
    (hp : ∀ i j, M.pivot (t i j)=M.pivot (t i 0))
    (matchL : ∀ i, Function.Injective (M.left ∘ t i)) (matchR : ∀ i, Function.Injective (M.right ∘ t i))
    (oneL : ∀ i j, M.left (t i 0)=M.left (t j 0) → M.left ∘ t i=M.left ∘ t j)
    (oneR : ∀ i j, M.right (t i 0)=M.right (t j 0) → M.right ∘ t i=M.right ∘ t j) :
    Fintype.card I ≤ 2*N := by
  let tuple (i : I) : Edge := (M.left ∘ t i,M.right ∘ t i)
  let E := univ.image tuple
  choose rep hrep' hrep using fun e : E => mem_image.mp e.property
  have vertices (f : Edge → Tuple) (g : ℂ → ℂ) (hfg : ∀ i, f (tuple i)=g ∘ t i) (hpin : ∀ i, g (t i 0) ∈ T.pins)
      (one : ∀ i j, g (t i 0)=g (t j 0) → g ∘ t i=g ∘ t j) : (E.image f).card ≤ T.pins.card := by
    apply card_le_card_of_injOn (fun x => x 0)
    · intro a ha; obtain ⟨e,he,rfl⟩ := mem_image.mp ha; obtain ⟨i,_,rfl⟩ := mem_image.mp he
      rw [hfg]; exact hpin i
    · intro a ha b hb h; obtain ⟨e,he,rfl⟩ := mem_image.mp ha; obtain ⟨e',he',rfl⟩ := mem_image.mp hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp he; obtain ⟨j,_,rfl⟩ := mem_image.mp he'; simp only [hfg] at h ⊢; exact one _ _ h
  have hE : E.card ≤ N := cap E (vertices _ _ (fun _ => rfl) (fun i => (M.labels _ (hm i 0)).2.1) oneL)
    (vertices _ _ (fun _ => rfl) (fun i => (M.labels _ (hm i 0)).2.2) oneR) (fun e => M.pivot (t (rep e) 0)) (fun e => t (rep e))
    (fun a b hh => by
      have eq := global (a₁ := (rep a.1,a.2)) (a₂ := (rep b.1,b.2)) hh
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
      exact Prod.ext (Subtype.ext ((hrep _).symm.trans ((congrArg tuple h₁).trans (hrep _)))) h₂)
    (fun e => by rw [← hrep e]; exact ⟨matchL _,matchR _⟩) (fun e j => by rw [← hrep e]; exact ⟨hm .., (M.key_eq _ (hm ..)).trans (by rw [hp]; rfl)⟩)
  have hle : (univ : Finset I).card ≤ 2*E.card := by
    apply card_le_mul_card_image; intro e _
    by_cases proper : e.1 0 = e.2 0
    · have he : (univ.filter fun i => tuple i=e) = ∅ := eq_empty_iff_forall_notMem.mpr (fun i h => by
        have hh := (mem_filter.mp h).2; rw [← hh] at proper; exact (M.distinct _ (hm i 0)).2.2 proper)
      simp [he]
    · refine (card_le_card_of_injOn (fun i => t i 0) (t := choices (e.1 0) (e.2 0)) ?_ ?_).trans (card_choices_le ..)
      · intro i hi; obtain ⟨_,h⟩ := mem_filter.mp hi; rw [← h] at proper ⊢
        exact mem_choices_of_unit proper (M.units _ (hm i 0)).2.1 (M.units _ (hm i 0)).2.2
      · intro i _ j _ h; exact congrArg Prod.fst (global (a₁ := (i,0)) (a₂ := (j,0)) h)
  exact (by simpa only [card_univ] using hle : Fintype.card I ≤ 2*E.card).trans (Nat.mul_le_mul_left _ hE)


variable {α β : Type*}

theorem amplify (M : Layout T) {L N J : ℕ} (hL : 0 < L) (packet : PacketCap T N)
    (l : ℂ → α) (r : ℂ → β) (hleft : ∀ j, (T.pins.filter (fun p => l p=j)).card ≤ L)
    (hright : ∀ j, (T.pins.filter (fun p => r p=j)).card ≤ L) (S : Finset ℂ) (hs : S ⊆ T.sites)
    (vis : ∀ c, ((S.filter (fun z => M.pivot z=c)).image (fun z => (l (M.left z),r (M.right z)))).card ≤ J) :
    S.card ≤ 28*T.pins.card*J + 4*L^15*N := by
  let bin (z : ℂ) := (l (M.left z),r (M.right z))
  let key (z : ℂ) := (bin z,M.pivot z)
  let K := S.image key; let row (k : (α × β) × ℂ) := S.filter fun z => key z=k
  let heavy := K.filter fun k => 28 ≤ (row k).card
  have rowm (k) (z : ℂ) (hz : z ∈ row k) := (mem_filter.mp hz)
  have side {c u : ℂ} (A : Finset ℂ) (hA : ∀ z ∈ A, z ∈ T.sites ∧ M.pivot z=c ∧ M.left z=u) : A.card ≤ 2 := by
    apply two_sites A c u; intro z hz; obtain ⟨ht,hc,hu⟩ := hA z hz; rw [← hc,← hu]
    exact ⟨(M.distinct _ ht).1,(M.units _ ht).1,(M.units _ ht).2.1⟩
  have left (k : (α × β) × ℂ) (p : ℂ) : ((row k).filter fun z => M.left z=p).card ≤ 2 := by
    apply side (c := k.2) (u := p); intro z hz; obtain ⟨hr,hp⟩ := mem_filter.mp hz
    exact ⟨hs (rowm _ _ hr).1,congrArg Prod.snd (rowm _ _ hr).2,hp⟩
  have right (k : (α × β) × ℂ) (p : ℂ) : ((row k).filter fun z => M.right z=p).card ≤ 2 := by
    apply two_sites _ k.2 p; intro z hz; obtain ⟨hr,hp⟩ := mem_filter.mp hz
    obtain ⟨hz,hk⟩ := rowm _ _ hr; have hc : M.pivot z=k.2 := congrArg Prod.snd hk
    rw [← hc,← hp]; exact ⟨(M.distinct _ (hs hz)).2.1,(M.units _ (hs hz)).1,(M.units _ (hs hz)).2.2⟩
  have rowcap (k) : (row k).card ≤ 2*L := by
    apply (card_le_mul_card_image_of_maps_to (f := M.left) (t := T.pins.filter (fun p => l p=k.1.1)) ?_ 2 (fun p _ => left k p)).trans
      (Nat.mul_le_mul_left _ (hleft _))
    intro z hz; obtain ⟨hz,hk⟩ := rowm _ _ hz
    exact mem_filter.mpr ⟨(M.labels _ (hs hz)).2.1,congrArg (fun t => t.1.1) hk⟩
  have nk : K.card ≤ J*T.pins.card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.snd)
    · intro k hk; obtain ⟨z,hz,rfl⟩ := mem_image.mp hk; exact (M.labels _ (hs hz)).1
    · intro c _; apply le_trans _ (vis c); apply card_le_card_of_injOn Prod.fst
      · intro k hk; obtain ⟨hk,hc⟩ := mem_filter.mp hk; obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hc⟩,rfl⟩
      · intro i hi j hj he; exact Prod.ext he ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  obtain ⟨nL,locL⟩ := local_numbers _ l hL hleft; obtain ⟨nR,locR⟩ := local_numbers _ r hL hright
  choose t ht htl htr using (fun k : heavy => greedy M.left M.right 7 (row k) (left k) (right k) (mem_filter.mp k.property).2)
  have mem (k : heavy) (i) := (rowm _ _ (ht k i)).1
  have addr (k : heavy) (i) := (rowm _ _ (ht k i)).2
  let col (k : heavy) := (nL ∘ M.left ∘ t k,nR ∘ M.right ∘ t k)
  have hHE : heavy.card ≤ (2*N)*L^14 := by
    have hh : (univ : Finset heavy).card ≤ (2*N)*(univ : Finset ((Fin 7 → Fin L) × (Fin 7 → Fin L))).card := by
      apply card_le_mul_card_image_of_maps_to (f := col) (fun _ _ => mem_univ _)
      intro d _; let C := univ.filter fun k : heavy => col k=d
      let w (k : C) := t k.val
      have eq (k : C) : col k.val=d := (mem_filter.mp k.property).2
      have yn (k : C) (i) : w k i ∈ T.sites := hs (mem k.val i)
      have add (k : C) (i) : key (w k i)=k.val.val := addr k.val i
      apply le_trans (by simp only [Fintype.card_coe,le_refl] : C.card ≤ Fintype.card C)
      refine synchronized M packet w yn ?_ ?_ (fun k => htl k.val) (fun k => htr k.val) ?_ ?_
      · intro a b he; have hkey := (add a.1 a.2).symm.trans ((congrArg key he).trans (add b.1 b.2))
        have hk : a.1=b.1 := Subtype.ext (Subtype.ext hkey)
        change w a.1 a.2 = w b.1 b.2 at he; rw [hk] at he
        apply Prod.ext hk; apply htl b.1.val; exact congrArg M.left he
      · intro k i; exact congrArg Prod.snd ((add k i).trans (add k 0).symm)
      · intro a b h0; funext i; apply locL _ (M.labels _ (yn a i)).2.1 _ (M.labels _ (yn b i)).2.1
        · have hkey := congrArg (fun (k : (α × β) × ℂ) => k.1.1) ((add a i).trans (add a 0).symm)
          exact hkey.trans ((congrArg l h0).trans (congrArg (fun (k : (α × β) × ℂ) => k.1.1) ((add b 0).trans (add b i).symm)))
        · exact congrArg (fun e => e.1 i) ((eq a).trans (eq b).symm)
      · intro a b h0; funext i; apply locR _ (M.labels _ (yn a i)).2.2 _ (M.labels _ (yn b i)).2.2
        · have hkey := congrArg (fun (k : (α × β) × ℂ) => k.1.2) ((add a i).trans (add a 0).symm)
          exact hkey.trans ((congrArg r h0).trans (congrArg (fun (k : (α × β) × ℂ) => k.1.2) ((add b 0).trans (add b i).symm)))
        · exact congrArg (fun e => e.2 i) ((eq a).trans (eq b).symm)
    simpa [Fintype.card_fun,show L^14=L^7*L^7 by ring] using hh
  have count := card_eq_sum_card_image key S
  change S.card = ∑ k ∈ K, (row k).card at count
  have hsplit := sum_filter_add_sum_filter_not K (fun k => 28 ≤ (row k).card) (fun k => (row k).card)
  have heavyCost : (∑ k ∈ heavy,(row k).card) ≤ heavy.card*(2*L) := by simpa using sum_le_sum (s := heavy) (fun k _ => rowcap k)
  have lightCost : (∑ k ∈ K.filter (fun k => ¬28 ≤ (row k).card),(row k).card) ≤ K.card*28 := by
    apply le_trans (sum_le_sum (fun k hk => (lt_of_not_ge (mem_filter.mp hk).2).le : ∀ k ∈ K.filter (fun k => ¬28 ≤ (row k).card), (row k).card ≤ 28))
    simpa using Nat.mul_le_mul_right 28 (card_filter_le ..)
  change (∑ k ∈ heavy,(row k).card) + _ = _ at hsplit
  nlinarith only [count,hsplit,heavyCost,lightCost,Nat.mul_le_mul_right 28 nk,Nat.mul_le_mul_right (2*L) hHE]

end
end MateGate
