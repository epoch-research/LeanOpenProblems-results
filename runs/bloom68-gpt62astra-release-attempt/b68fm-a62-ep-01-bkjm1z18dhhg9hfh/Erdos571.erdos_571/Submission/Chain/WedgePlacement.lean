import Submission.Chain.WedgeLane
import Submission.Chain.GeometryEdges

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Place the chain's original vertex names in the universal menu. `dep`
includes a harmless shift by `l*k` so the first site is on the rich side.
A B site is a hub under its short pin; all of its incident lanes own separate
ports. An A site is itself a port under its short pin. -/
namespace SC.Wedge
open Finset
open scoped Classical
noncomputable section

variable {I : Type}

def dep (k l i : ℕ) := (i+l)*k
def level (k l i : ℕ) := (i+l)*(k/2)

def siteStem (k l i : ℕ) (key : ℕ → I) :=
  (key (pin i), if bit (dep k l i) then key (site i) else key (pin i))

def siteAtom (k l i : ℕ) (key : ℕ → I) :=
  endpoint (bit (dep k l i)) (bit (level k l i)) (siteStem k l i key) (key (site i))

def pinAtom (k l i : ℕ) (key : ℕ → I) :=
  if bit (dep k l i) then top (bit (level k l i)) (key (pin i))
  else hub (bit (level k l i)) (key (pin i)) (key (pin i))

def legLane (k l i a : ℕ) (key : ℕ → I) : Lane I :=
  ⟨k,level k l i,dep k l i % 2,siteStem k l i key,(key (leg i a k),key (leg i a k)),fun j ↦ key (leg i a j)⟩

def railLane (k l i : ℕ) (key : ℕ → I) : Lane I :=
  ⟨k,level k l i,dep k l i % 2,siteStem k l i key,siteStem k l (i+1) key,fun j ↦ key (rail k i j)⟩

private theorem parity_ok {k l i : ℕ} (hk : 2≤k) : 2≤k ∧ dep k l i % 2 ≤ 1 ∧ (dep k l i % 2=1 → k%2=1) := by
  refine ⟨hk,by omega,?_⟩
  intro hs; by_contra! hn; have hz : k%2=0 := by omega
  simp [dep,Nat.mul_mod,hz] at hs

private theorem leg_ok {k} (hk : 2≤k) (l i a) (key : ℕ → I) : (legLane k l i a key).OK := parity_ok hk
private theorem rail_ok {k} (hk : 2≤k) (l i) (key : ℕ → I) : (railLane k l i key).OK := parity_ok hk

private lemma bit_mod_add (n j : ℕ) : bit (n%2+j) = bit (n+j) := by simp [bit,Nat.mod_add_mod]
private lemma bit_mod (n : ℕ) : bit (n%2) = bit n := by simp [bit]
private lemma dep_succ (k l i : ℕ) : dep k l (i+1) = dep k l i + k := by unfold dep; ring
private lemma level_succ (k l i : ℕ) : level k l (i+1) = level k l i + k/2 := by unfold level; ring

private theorem leg_zero_atom (k l i a) (key : ℕ → I) : (legLane k l i a key).put 0 = siteAtom k l i key := by
  simp only [Lane.put_zero,legLane,siteAtom,bit_mod,leg_zero]

private theorem rail_zero_atom (k l i) (key : ℕ → I) : (railLane k l i key).put 0 = siteAtom k l i key := by
  simp only [Lane.put_zero,railLane,siteAtom,bit_mod,rail_zero]

private theorem rail_end_atom {k} (hk : 2≤k) (l i) (key : ℕ → I) : (railLane k l i key).put k = siteAtom k l (i+1) key := by
  exact (Lane.put_end _ (rail_ok hk l i key)).trans (by
    simp only [railLane,bit_mod_add,siteAtom,dep_succ,level_succ,rail_end (show 0<k by omega)])

/-- At a long tip *every* address coordinate is determined by the shared
label alone, including when the tip is a hub rather than a port. -/
private theorem leg_end_atom {k} (hk : 2≤k) (l i a) (key : ℕ → I) : (legLane k l i a key).put k =
    endpoint (bit (dep k l i+k)) (bit (level k l i+k/2)) (key (leg i a k),key (leg i a k)) (key (leg i a k)) := by
  exact (Lane.put_end _ (leg_ok hk ..)).trans (by simp only [legLane,bit_mod_add])

/-- Total on labels as required by `Lab`; only positions in the chain are used. -/
def piece (k l : ℕ) (key : ℕ → I) (x : ℕ) : Atom I :=
  let a := x/4
  match x%4 with
  | 0 => siteAtom k l a key
  | 1 => pinAtom k l a key
  | 2 => (legLane k l a.unpair.1 a.unpair.2.unpair.1 key).put a.unpair.2.unpair.2
  | _ => (railLane k l a.unpair.1 key).put a.unpair.2

@[simp] theorem piece_site (k l i) (key : ℕ → I) : piece k l key (site i) = siteAtom k l i key := by simp [piece,site]
@[simp] theorem piece_pin (k l i) (key : ℕ → I) : piece k l key (pin i) = pinAtom k l i key := by simp [piece,pin,Nat.mul_add_div]
@[simp] theorem piece_arm (k l i a j) (key : ℕ → I) : piece k l key (arm i a j) = (legLane k l i a key).put j := by simp [piece,arm,Nat.mul_add_div]
@[simp] theorem piece_link (k l i j) (key : ℕ → I) : piece k l key (link i j) = (railLane k l i key).put j := by simp [piece,link,Nat.mul_add_div]

theorem piece_leg (k l i a j) (key : ℕ → I) : piece k l key (leg i a j) = (legLane k l i a key).put j := by
  cases j <;> simp only [leg_zero,leg_succ,piece_site,piece_arm,leg_zero_atom]

theorem piece_rail {k} (hk : 2≤k) (l i j) (key : ℕ → I) : piece k l key (rail k i j) = (railLane k l i key).put j := by
  by_cases h0 : j=0
  · subst j; simp only [rail_zero,piece_site,rail_zero_atom]
  by_cases he : j=k
  · subst j; simp [rail_end (show 0<k by omega),rail_end_atom hk]
  simp [rail,h0,he]

private theorem id_site (k l i) (key : ℕ → I) : ident (siteAtom k l i key) = key (site i) := by
  cases h : bit (dep k l i) <;> simp [siteAtom,endpoint,h,siteStem,ident,hub,leaf]

private theorem id_pin (k l i) (key : ℕ → I) : ident (pinAtom k l i key) = key (pin i) := by
  cases h : bit (dep k l i) <;> simp [pinAtom,h,ident,top,hub]

/-- The last coordinate recovers the key at every position (interior disjointness
is not deduced merely from distinctness of the individual paths). -/
theorem ident_piece {k m l h x} (hk : 2≤k) (key : ℕ → I) (hx : x∈(chain k m l h).verts) :
    ident (piece k l key x) = key x := by
  rcases mem_guard_verts_raw.mp hx with ⟨i,_,rfl⟩|⟨i,_,rfl⟩|⟨i,_,a,_,j,hj,rfl⟩|⟨i,_,j,hj,rfl⟩
  · simp only [piece_site,id_site]
  · simp only [piece_pin,id_pin]
  · rw [piece_leg]
    by_cases h0 : j=0
    · subst j; simp only [leg_zero_atom,id_site,leg_zero]
    by_cases he : j=k
    · subst j; rw [leg_end_atom hk]; unfold endpoint; split <;> rfl
    exact Lane.ident_internal _ (Nat.pos_of_ne_zero h0) (lt_of_le_of_ne hj he)
  · rw [piece_rail hk]
    by_cases h0 : j=0
    · subst j; simp only [rail_zero_atom,id_site,rail_zero]
    by_cases he : j=k
    · subst j; simp only [rail_end_atom hk,id_site,rail_end (show 0<k by omega)]
    exact Lane.ident_internal _ (Nat.pos_of_ne_zero h0) (lt_of_le_of_ne hj he)

private theorem shifted_bit (k l i j : ℕ) : bit (dep k l i+j) = xor (bit (i*k+j)) (bit (l*k)) := by
  rw [show dep k l i+j = (i*k+j)+l*k by unfold dep; ring]; exact parity_add_xor ..

private theorem shade_site (k l i) (key : ℕ → I) : shade (siteAtom k l i key) = bit (dep k l i) := by
  cases h : bit (dep k l i) <;> simp [siteAtom,h,endpoint,leaf,hub,shade]

private theorem shade_pin (k l i) (key : ℕ → I) : shade (pinAtom k l i key) = bit (dep k l i+1) := by
  have hn : bit (dep k l i+1) = !bit (dep k l i) := Bool.eq_not_of_ne (parity_succ_ne _).symm
  cases h : bit (dep k l i) <;> simp [pinAtom,h,hn,top,hub,shade]

theorem shade_piece {k m l h x} (hk : 2≤k) (key : ℕ → I) (hx : x∈(chain k m l h).verts) :
    shade (piece k l key x) = xor (chainSide k x) (bit (l*k)) := by
  rcases mem_guard_verts_raw.mp hx with ⟨i,_,rfl⟩|⟨i,_,rfl⟩|⟨i,_,a,_,j,_,rfl⟩|⟨i,_,j,_,rfl⟩
  · simpa only [piece_site,shade_site,chainSide_site,Nat.add_zero,bit] using shifted_bit k l i 0
  · simpa only [piece_pin,shade_pin,chainSide_pin,bit] using shifted_bit k l i 1
  · rw [piece_leg,Lane.shade_put]; simpa only [legLane,chainSide_leg,bit,Nat.mod_add_mod] using shifted_bit k l i j
  · rw [piece_rail hk,Lane.shade_put]; simpa only [railLane,chainSide_rail,bit,Nat.mod_add_mod] using shifted_bit k l i j

theorem near_piece {k m l h} (hk : 2≤k) (key : ℕ → I) {e} (he : e ∈ (chain k m l h).edges) :
    Near (piece k l key e.1) (piece k l key e.2) := by
  rcases mem_guard_edges_iff.mp he with ⟨i,_,rfl⟩|⟨i,_,a,_,j,hj,rfl⟩|⟨i,_,j,hj,rfl⟩
  · simp only [piece_site,piece_pin]; cases hb : bit (dep k l i) <;> simp only [siteAtom,siteStem,endpoint,pinAtom,hb,Bool.false_eq_true,if_false,if_true]
    · exact Or.inr (Touch.hl ..)
    · exact Or.inr (Touch.th ..)
  · simp only [piece_leg]; exact Lane.near_put _ (leg_ok hk ..) hj
  · simp only [piece_rail hk]; exact Lane.near_put _ (rail_ok hk ..) hj

/-- Agreement of the keys only on the actual roots suffices for agreement of
all their full menu addresses. -/
theorem shared_piece {k m l h} (hk : 2≤k) {a b : ℕ → I} (he : ∀ x ∈ (chain k m l h).roots, a x = b x)
    {x} (hx : x ∈ (chain k m l h).roots) : piece k l a x = piece k l b x := by
  rcases mem_guard_roots_raw.mp hx with ⟨i,_,rfl⟩|⟨i,_,s,_,rfl⟩|⟨hf,_⟩|⟨hf,_⟩
  · simp only [piece_pin,pinAtom,he _ hx]
  · simp only [piece_leg,leg_end_atom hk,he _ hx]
  · contradiction
  · contradiction

end
end SC.Wedge
