import Submission.Proof.AffinePanels21

/-! # Concrete disjoint-color panel bound for empirical prime rows. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped BigOperators Classical
namespace Erdos970.Panel21

structure Shelf where
  primes : Finset ℕ
  h : ℝ

def Shelf.idx (s : Shelf) (q : Fin s.primes.card) : s.primes := s.primes.equivFin.symm q

abbrev Shelf.bin (s : Shelf) : Bin where
  count := s.primes.card
  modPred q := (s.idx q).1 - 1
  h := s.h

def Shelf.IsPrime (s : Shelf) : Prop := ∀ p∈s.primes, Nat.Prime p

def density (s : Shelf) : ℝ := s.primes.sum (fun p : ℕ => 1/(p:ℝ))

lemma Shelf.p_idx {s : Shelf} (hp : s.IsPrime) (q : Fin s.primes.card) : s.bin.p q = (s.idx q).1 :=
  Nat.sub_add_cancel (hp _ (s.idx q).2).pos

lemma Shelf.sum_idx (s : Shelf) (f : ℕ→ℝ) : ∑ i, f (s.idx i) = ∑ p∈s.primes, f p := by
  exact (s.primes.equivFin.symm.sum_comp (fun j => f j.val)).trans (sum_subtype _ (by simp) _).symm

lemma Shelf.prod_idx (s : Shelf) (f : ℕ→ℕ) : ∏ i, f (s.idx i) = ∏ p∈s.primes, f p := by
  exact (s.primes.equivFin.symm.prod_comp (fun j => f j.val)).trans (prod_subtype _ (by simp) _).symm

lemma density_eq {s : Shelf} (hp : s.IsPrime) : s.bin.s = density s := by
  unfold Bin.s density; simp_rw [s.p_idx hp]; exact s.sum_idx (fun p : ℕ => 1/(p:ℝ))

def arcTemplate (A : ∀ p, Arc p) : Template := fun b q => (A (b.p q)).perm

def obs (L : List Shelf) (A : ∀ p, Arc p) (i j : ℕ) : ℝ :=
  (L.map fun s => ∑ p∈s.primes, if (A p).hit i j then (1:ℝ) else 0).prod

lemma obs_eq {L : List Shelf} (hp : ∀ s∈L, s.IsPrime) (A : ∀ p, Arc p) (i j : ℕ) :
    mult (L.map Shelf.bin) (labels (arcTemplate A) _ i) j = obs L A i j := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    change (load s.bin _ j) * mult (L.map Shelf.bin) (labels (arcTemplate A) _ i) j = _ * obs L A i j
    rw [ih (fun r hr => hp r (List.mem_cons_of_mem _ hr))]; congr 1
    change (∑ q, if j%(s.bin.p q) = ((A (s.bin.p q)).perm (Fin.ofNat _ i)).val then (1:ℝ) else 0) = _
    simp only [Arc.perm_hit]
    rw [←s.sum_idx (fun p : ℕ => if (A p).hit i j then (1:ℝ) else 0)]
    refine sum_congr rfl (fun q _ => ?_); exact congrArg (fun p => if (A p).hit i j then (1:ℝ) else 0) (s.p_idx (hp _ (List.mem_cons_self ..)) q)

/-- The conditions imposed separately on the disjoint color bins assigned
to the ordered positions of a pattern. No lower bound for a colored
bin's own reciprocal mass is needed. -/
structure Ready (c : ℕ) (K : ℝ) (L : List Shelf) : Prop where
  disj : L.Pairwise (fun s t => Disjoint s.primes t.primes)
  prime : ∀ s ∈ L, s.IsPrime
  core : ∀ s∈L, ∀ p∈s.primes, c.Coprime p
  hpos : ∀ s ∈ L, 0 < s.h
  hone : ∀ s ∈ L, s.h ≤ 1
  dens : ∀ s ∈ L, density s ≤ s.h
  safe : ∀ s∈L, ∀ p∈s.primes, K ≤ s.h * p

lemma Ready.core' {c K L} (H : Ready c K L) : ∀ b∈L.map Shelf.bin, ∀ q, c.Coprime (b.p q) := by
  intro b hb; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
  intro q; rw [s.p_idx (H.prime _ hs)]; exact H.core _ hs _ (s.idx q).2

lemma Ready.inside {c K L} (H : Ready c K L) : Inside (L.map Shelf.bin) := by
  intro b hb; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
  intro q r hqr; rw [s.p_idx (H.prime _ hs), s.p_idx (H.prime _ hs)]
  refine (Nat.coprime_primes (H.prime _ hs _ (s.idx q).2) (H.prime _ hs _ (s.idx r).2)).mpr (fun h => hqr ?_)
  exact s.primes.equivFin.symm.injective (Subtype.ext h)

lemma separated_map {L : List Shelf} (hdisj : L.Pairwise fun s t => Disjoint s.primes t.primes)
    (hp : ∀ s∈L, s.IsPrime) : Separated (L.map Shelf.bin) := by
  induction L with
  | nil => exact .nil
  | cons s L ih =>
    obtain ⟨hf,ha⟩ := List.pairwise_cons.mp hdisj
    apply List.pairwise_cons.mpr; refine ⟨?_, ih ha (fun r hr => hp r (List.mem_cons_of_mem _ hr))⟩
    intro t ht; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    have hs := hp s (List.mem_cons_self ..); have hr' := hp r (List.mem_cons_of_mem _ hr)
    intro q j; rw [s.p_idx hs,r.p_idx hr']; apply (Nat.coprime_primes (hs _ (s.idx q).2) (hr' _ (r.idx j).2)).mpr
    exact ne_of_mem_of_not_mem (s.idx q).2 (Finset.disjoint_right.mp (hf r hr) (r.idx j).2)

lemma Ready.allowed {c K L} (H : Ready c K L) : Allowed K (L.map Shelf.bin) := by
  intro b hb; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
  refine ⟨H.hpos _ hs,H.hone _ hs,(density_eq (H.prime _ hs)).le.trans (H.dens _ hs),fun q => ?_⟩
  rw [s.p_idx (H.prime _ hs)]; exact H.safe _ hs _ (s.idx q).2

lemma price_map (L : List Shelf) : price (L.map Shelf.bin) = (L.map Shelf.h).prod := by
  induction L with
  | nil => rfl
  | cons s L ih => exact congrArg (s.h* ·) ih

lemma intensity_map {L : List Shelf} (hp : ∀ s∈L, s.IsPrime) : intensity (L.map Shelf.bin) = (L.map density).prod := by
  induction L with
  | nil => rfl
  | cons s L ih => simp only [List.map_cons, List.prod_cons, intensity, density_eq (hp _ (List.mem_cons_self ..)), ih (fun r hr => hp _ (List.mem_cons_of_mem _ hr))]

def period (L : List Shelf) : ℕ := (L.map (fun s => ∏ p∈s.primes, p)).prod

def shape (L : List Shelf) : ℝ := (L.map (fun s => 4+s.primes.sum (fun p : ℕ => (p:ℝ)))).prod

lemma prodP_map {L : List Shelf} (hp : ∀ s∈L, s.IsPrime) : prodP (L.map Shelf.bin) = period L := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    simp only [List.map_cons, prodP,period,List.prod_cons, s.p_idx (hp _ (List.mem_cons_self ..))]
    rw [ih (fun r hr => hp _ (List.mem_cons_of_mem _ hr)),s.prod_idx (fun p => p),mul_comm]; rfl

lemma families_map {L : List Shelf} (hp : ∀ s∈L, s.IsPrime) : families (L.map Shelf.bin) = shape L := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    simp only [List.map_cons, families,shape,List.prod_cons,s.p_idx (hp _ (List.mem_cons_self ..))]
    rw [ih (fun r hr => hp _ (List.mem_cons_of_mem _ hr)), s.sum_idx (fun p : ℕ => (p:ℝ))]; rfl


/-- Actual empirical color product moment for any consecutive `T` starts.
The true small-core set and arbitrary bounded site weights may be different
at each of its `c` residue classes. All start and slot slopes in `A` are
units, so every affine test is on its actual residue, not an independent-site
surrogate. -/
theorem color_moment {c T : ℕ} [NeZero c] [NeZero T] {L : List Shelf} (A : Fin c → (p:ℕ) → Arc p)
    (S : Fin c→Finset ℕ) (u : Fin c→ℕ→ℝ) {N : ℕ} {B K D : ℝ} (k : ℕ)
    (hB : 0≤B) (hu : ∀ x j, j∈S x → |u x j|≤B) (hN : ∀ x, S x⊆range N)
    (hD : 1≤D) (H : Ready c K L) (hsize : 16*D^3*((4*D)^L.length)^2 ≤ K)
    (hr : K ≤ N*(L.map Shelf.h).prod) :
    avg (fun i : Fin T => |∑ j∈S (Fin.ofNat c i),
      u (Fin.ofNat c i) j * (obs L (A (Fin.ofNat c i)) i j - (L.map density).prod)|^k) ≤
    (1+(c:ℝ)*period L/T)*((2*B*(L.length*(N*(L.map Shelf.h).prod/D)))^k +
      (N*(B*shape L))^k * (2*N*(shape L*Real.exp (-D)))) := by
  have h := empirical_moment (T:=T) (fun x => arcTemplate (A x)) H.core' H.inside (separated_map H.disj H.prime)
    S u k hB hu hN hD H.allowed (by simpa using hsize) (by simpa [price_map] using hr)
  simpa only [tol,stat,centered,obs_eq H.prime,intensity_map H.prime,width,List.length_map,price_map,
    families_map H.prime,prodP_map H.prime] using h

/-- Direct rarity of each disjoint-panel diagnostic (before histograms
combine repeated colors), allowing any core-residue-dependent affine arcs. -/
theorem color_catalog {c T : ℕ} [NeZero c] {L : List Shelf} (A : Fin c → (p:ℕ) → Arc p)
    (S : Fin c→Finset ℕ) {N : ℕ} {K D : ℝ} (hN : ∀ x, S x⊆range N)
    (hD : 1≤D) (H : Ready c K L) (hsize : 16*D^3*((4*D)^L.length)^2 ≤ K)
    (hr : K ≤ N*(L.map Shelf.h).prod) :
    (((range T).filter fun i => L.length * (N*(L.map Shelf.h).prod/D) <
      |(∑ j∈S (Fin.ofNat c i), obs L (A (Fin.ofNat c i)) i j) - (S (Fin.ofNat c i)).card * (L.map density).prod|).card:ℝ) ≤
      (T+(c:ℝ)*period L) * (shape L*Real.exp (-D)) := by
  have h := empirical_catalog (T:=T) (fun x => arcTemplate (A x)) H.core' H.inside (separated_map H.disj H.prime)
    S hN hD H.allowed (by simpa using hsize) (by simpa [price_map] using hr)
  simpa only [drift,row,obs_eq H.prime,intensity_map H.prime,width,List.length_map,price_map,
    families_map H.prime,prodP_map H.prime] using h

end Erdos970.Panel21
