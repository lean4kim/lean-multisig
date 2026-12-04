/-
  LeanMultisig.Wire.Curve25519
  Zero-heap sBPF-compatible Ed25519 compressed-point decompression check
  (`ed25519IsOnCurvePtr`), matching `curve25519-dalek::CompressedEdwardsY::decompress().is_some()`
  and `LeanSVM.Verify.ed25519IsOnCurve`.

  Uses 10-limb radix-2^25.5 (`[26, 25, 26, 25, 26, 25, 26, 25, 26, 25]` bits)
  field elements in GF(2^255 - 19) stored on stack (80 bytes each), avoiding
  all 128-bit multiplication splits on sBPF.
-/
import LeanSVM

namespace LeanMultisig.Wire.Curve25519

open LeanSVM

abbrev mask26 : UInt64 := 0x3FFFFFF
abbrev mask25 : UInt64 := 0x1FFFFFF

/-- Load a 32-byte little-endian pubkey at `pkPtr` into 10 limbs (80 bytes) at `fePtr`,
    masking off bit 255 (the sign bit). -/
@[noinline] def feFromBytes (fePtr pkPtr : Ptr) : SolanaM Unit := do
  let w0 ← rawLoadU64 pkPtr
  let w1 ← rawLoadU64 (pkPtr + 8)
  let w2 ← rawLoadU64 (pkPtr + 16)
  let w3 ← rawLoadU64 (pkPtr + 24)
  rawStoreU64 fePtr        (w0 &&& mask26)
  rawStoreU64 (fePtr + 8)  ((w0 >>> 26) &&& mask25)
  rawStoreU64 (fePtr + 16) (((w0 >>> 51) ||| (w1 <<< 13)) &&& mask26)
  rawStoreU64 (fePtr + 24) ((w1 >>> 13) &&& mask25)
  rawStoreU64 (fePtr + 32) ((w1 >>> 38) &&& mask26)
  rawStoreU64 (fePtr + 40) (w2 &&& mask25)
  rawStoreU64 (fePtr + 48) ((w2 >>> 25) &&& mask26)
  rawStoreU64 (fePtr + 56) (((w2 >>> 51) ||| (w3 <<< 13)) &&& mask25)
  rawStoreU64 (fePtr + 64) ((w3 >>> 12) &&& mask26)
  rawStoreU64 (fePtr + 72) ((w3 >>> 38) &&& mask25)

/-- Canonicalize a 10-limb field element in-place so its value is in `[0, p)` where `p = 2^255 - 19`. -/
@[noinline] def feReduce (fePtr : Ptr) : SolanaM Unit := do
  let h0 ← rawLoadU64 fePtr
  let h1 ← rawLoadU64 (fePtr + 8)
  let h2 ← rawLoadU64 (fePtr + 16)
  let h3 ← rawLoadU64 (fePtr + 24)
  let h4 ← rawLoadU64 (fePtr + 32)
  let h5 ← rawLoadU64 (fePtr + 40)
  let h6 ← rawLoadU64 (fePtr + 48)
  let h7 ← rawLoadU64 (fePtr + 56)
  let h8 ← rawLoadU64 (fePtr + 64)
  let h9 ← rawLoadU64 (fePtr + 72)
  -- Carry chain
  let c0 := h0 >>> 26; let h0 := h0 &&& mask26; let h1 := h1 + c0
  let c1 := h1 >>> 25; let h1 := h1 &&& mask25; let h2 := h2 + c1
  let c2 := h2 >>> 26; let h2 := h2 &&& mask26; let h3 := h3 + c2
  let c3 := h3 >>> 25; let h3 := h3 &&& mask25; let h4 := h4 + c3
  let c4 := h4 >>> 26; let h4 := h4 &&& mask26; let h5 := h5 + c4
  let c5 := h5 >>> 25; let h5 := h5 &&& mask25; let h6 := h6 + c5
  let c6 := h6 >>> 26; let h6 := h6 &&& mask26; let h7 := h7 + c6
  let c7 := h7 >>> 25; let h7 := h7 &&& mask25; let h8 := h8 + c7
  let c8 := h8 >>> 26; let h8 := h8 &&& mask26; let h9 := h9 + c8
  let c9 := h9 >>> 25; let h9 := h9 &&& mask25; let h0 := h0 + c9 * 19
  let c0b := h0 >>> 26; let h0 := h0 &&& mask26; let h1 := h1 + c0b
  let c1b := h1 >>> 25; let h1 := h1 &&& mask25; let h2 := h2 + c1b
  -- Conditional subtract p: compute q = carry out of (h + 19)
  let mut q := (h0 + 19) >>> 26
  q := (h1 + q) >>> 25
  q := (h2 + q) >>> 26
  q := (h3 + q) >>> 25
  q := (h4 + q) >>> 26
  q := (h5 + q) >>> 25
  q := (h6 + q) >>> 26
  q := (h7 + q) >>> 25
  q := (h8 + q) >>> 26
  q := (h9 + q) >>> 25
  if q != 0 then
    let h0 := h0 + 19
    let d0 := h0 >>> 26; let h0 := h0 &&& mask26; let h1 := h1 + d0
    let d1 := h1 >>> 25; let h1 := h1 &&& mask25; let h2 := h2 + d1
    let d2 := h2 >>> 26; let h2 := h2 &&& mask26; let h3 := h3 + d2
    let d3 := h3 >>> 25; let h3 := h3 &&& mask25; let h4 := h4 + d3
    let d4 := h4 >>> 26; let h4 := h4 &&& mask26; let h5 := h5 + d4
    let d5 := h5 >>> 25; let h5 := h5 &&& mask25; let h6 := h6 + d5
    let d6 := h6 >>> 26; let h6 := h6 &&& mask26; let h7 := h7 + d6
    let d7 := h7 >>> 25; let h7 := h7 &&& mask25; let h8 := h8 + d7
    let d8 := h8 >>> 26; let h8 := h8 &&& mask26; let h9 := h9 + d8
    let h9 := h9 &&& mask25
    rawStoreU64 fePtr        h0
    rawStoreU64 (fePtr + 8)  h1
    rawStoreU64 (fePtr + 16) h2
    rawStoreU64 (fePtr + 24) h3
    rawStoreU64 (fePtr + 32) h4
    rawStoreU64 (fePtr + 40) h5
    rawStoreU64 (fePtr + 48) h6
    rawStoreU64 (fePtr + 56) h7
    rawStoreU64 (fePtr + 64) h8
    rawStoreU64 (fePtr + 72) h9
  else
    rawStoreU64 fePtr        h0
    rawStoreU64 (fePtr + 8)  h1
    rawStoreU64 (fePtr + 16) h2
    rawStoreU64 (fePtr + 24) h3
    rawStoreU64 (fePtr + 32) h4
    rawStoreU64 (fePtr + 40) h5
    rawStoreU64 (fePtr + 48) h6
    rawStoreU64 (fePtr + 56) h7
    rawStoreU64 (fePtr + 64) h8
    rawStoreU64 (fePtr + 72) h9

/-- `out = a + b` (unreduced). -/
@[inline] def feAdd (out a b : Ptr) : SolanaM Unit := do
  rawStoreU64 out        ((← rawLoadU64 a)        + (← rawLoadU64 b))
  rawStoreU64 (out + 8)  ((← rawLoadU64 (a + 8))  + (← rawLoadU64 (b + 8)))
  rawStoreU64 (out + 16) ((← rawLoadU64 (a + 16)) + (← rawLoadU64 (b + 16)))
  rawStoreU64 (out + 24) ((← rawLoadU64 (a + 24)) + (← rawLoadU64 (b + 24)))
  rawStoreU64 (out + 32) ((← rawLoadU64 (a + 32)) + (← rawLoadU64 (b + 32)))
  rawStoreU64 (out + 40) ((← rawLoadU64 (a + 40)) + (← rawLoadU64 (b + 40)))
  rawStoreU64 (out + 48) ((← rawLoadU64 (a + 48)) + (← rawLoadU64 (b + 48)))
  rawStoreU64 (out + 56) ((← rawLoadU64 (a + 56)) + (← rawLoadU64 (b + 56)))
  rawStoreU64 (out + 64) ((← rawLoadU64 (a + 64)) + (← rawLoadU64 (b + 64)))
  rawStoreU64 (out + 72) ((← rawLoadU64 (a + 72)) + (← rawLoadU64 (b + 72)))

/-- `out = a - b` (adds `2*p` to avoid underflow; assumes `b` limbs < 2^27). -/
@[inline] def feSub (out a b : Ptr) : SolanaM Unit := do
  let p0 : UInt64 := 0x7FFFFDA -- 2 * (2^26 - 19)
  let p1 : UInt64 := 0x3FFFFFE -- 2 * (2^25 - 1)
  let p2 : UInt64 := 0x7FFFFFE -- 2 * (2^26 - 1)
  rawStoreU64 out        ((← rawLoadU64 a)        + p0 - (← rawLoadU64 b))
  rawStoreU64 (out + 8)  ((← rawLoadU64 (a + 8))  + p1 - (← rawLoadU64 (b + 8)))
  rawStoreU64 (out + 16) ((← rawLoadU64 (a + 16)) + p2 - (← rawLoadU64 (b + 16)))
  rawStoreU64 (out + 24) ((← rawLoadU64 (a + 24)) + p1 - (← rawLoadU64 (b + 24)))
  rawStoreU64 (out + 32) ((← rawLoadU64 (a + 32)) + p2 - (← rawLoadU64 (b + 32)))
  rawStoreU64 (out + 40) ((← rawLoadU64 (a + 40)) + p1 - (← rawLoadU64 (b + 40)))
  rawStoreU64 (out + 48) ((← rawLoadU64 (a + 48)) + p2 - (← rawLoadU64 (b + 48)))
  rawStoreU64 (out + 56) ((← rawLoadU64 (a + 56)) + p1 - (← rawLoadU64 (b + 56)))
  rawStoreU64 (out + 64) ((← rawLoadU64 (a + 64)) + p2 - (← rawLoadU64 (b + 64)))
  rawStoreU64 (out + 72) ((← rawLoadU64 (a + 72)) + p1 - (← rawLoadU64 (b + 72)))

/-- `out = a * b mod p` (10-limb `ref10` `UInt64` multiplication). `out` may alias `a` or `b`. -/
@[noinline] def feMul (out a b : Ptr) : SolanaM Unit := do
  let f0 ← rawLoadU64 a;        let f1 ← rawLoadU64 (a + 8);  let f2 ← rawLoadU64 (a + 16); let f3 ← rawLoadU64 (a + 24); let f4 ← rawLoadU64 (a + 32)
  let f5 ← rawLoadU64 (a + 40); let f6 ← rawLoadU64 (a + 48); let f7 ← rawLoadU64 (a + 56); let f8 ← rawLoadU64 (a + 64); let f9 ← rawLoadU64 (a + 72)
  let g0 ← rawLoadU64 b;        let g1 ← rawLoadU64 (b + 8);  let g2 ← rawLoadU64 (b + 16); let g3 ← rawLoadU64 (b + 24); let g4 ← rawLoadU64 (b + 32)
  let g5 ← rawLoadU64 (b + 40); let g6 ← rawLoadU64 (b + 48); let g7 ← rawLoadU64 (b + 56); let g8 ← rawLoadU64 (b + 64); let g9 ← rawLoadU64 (b + 72)
  let f1_2 := f1 * 2; let f3_2 := f3 * 2; let f5_2 := f5 * 2; let f7_2 := f7 * 2; let f9_2 := f9 * 2
  let g1_19 := g1 * 19; let g2_19 := g2 * 19; let g3_19 := g3 * 19; let g4_19 := g4 * 19
  let g5_19 := g5 * 19; let g6_19 := g6 * 19; let g7_19 := g7 * 19; let g8_19 := g8 * 19; let g9_19 := g9 * 19

  let h0 := f0*g0 + f1_2*g9_19 + f2*g8_19 + f3_2*g7_19 + f4*g6_19 + f5_2*g5_19 + f6*g4_19 + f7_2*g3_19 + f8*g2_19 + f9_2*g1_19
  let h1 := f0*g1 + f1*g0      + f2*g9_19 + f3*g8_19   + f4*g7_19 + f5*g6_19   + f6*g5_19 + f7*g4_19   + f8*g3_19 + f9*g2_19
  let h2 := f0*g2 + f1_2*g1    + f2*g0    + f3_2*g9_19 + f4*g8_19 + f5_2*g7_19 + f6*g6_19 + f7_2*g5_19 + f8*g4_19 + f9_2*g3_19
  let h3 := f0*g3 + f1*g2      + f2*g1    + f3*g0      + f4*g9_19 + f5*g8_19   + f6*g7_19 + f7*g6_19   + f8*g5_19 + f9*g4_19
  let h4 := f0*g4 + f1_2*g3    + f2*g2    + f3_2*g1    + f4*g0    + f5_2*g9_19 + f6*g8_19 + f7_2*g7_19 + f8*g6_19 + f9_2*g5_19
  let h5 := f0*g5 + f1*g4      + f2*g3    + f3*g2      + f4*g1    + f5*g0      + f6*g9_19 + f7*g8_19   + f8*g7_19 + f9*g6_19
  let h6 := f0*g6 + f1_2*g5    + f2*g4    + f3_2*g3    + f4*g2    + f5_2*g1    + f6*g0    + f7_2*g9_19 + f8*g8_19 + f9_2*g7_19
  let h7 := f0*g7 + f1*g6      + f2*g5    + f3*g4      + f4*g3    + f5*g2      + f6*g1    + f7*g0      + f8*g9_19 + f9*g8_19
  let h8 := f0*g8 + f1_2*g7    + f2*g6    + f3_2*g5    + f4*g4    + f5_2*g3    + f6*g2    + f7_2*g1    + f8*g0    + f9_2*g9_19
  let h9 := f0*g9 + f1*g8      + f2*g7    + f3*g6      + f4*g5    + f5*g4      + f6*g3    + f7*g2      + f8*g1    + f9*g0

  let c0 := h0 >>> 26; let h0 := h0 &&& mask26; let h1 := h1 + c0
  let c4 := h4 >>> 26; let h4 := h4 &&& mask26; let h5 := h5 + c4
  let c1 := h1 >>> 25; let h1 := h1 &&& mask25; let h2 := h2 + c1
  let c5 := h5 >>> 25; let h5 := h5 &&& mask25; let h6 := h6 + c5
  let c2 := h2 >>> 26; let h2 := h2 &&& mask26; let h3 := h3 + c2
  let c6 := h6 >>> 26; let h6 := h6 &&& mask26; let h7 := h7 + c6
  let c3 := h3 >>> 25; let h3 := h3 &&& mask25; let h4 := h4 + c3
  let c7 := h7 >>> 25; let h7 := h7 &&& mask25; let h8 := h8 + c7
  let c4 := h4 >>> 26; let h4 := h4 &&& mask26; let h5 := h5 + c4
  let c8 := h8 >>> 26; let h8 := h8 &&& mask26; let h9 := h9 + c8
  let c9 := h9 >>> 25; let h9 := h9 &&& mask25; let h0 := h0 + c9 * 19
  let c0 := h0 >>> 26; let h0 := h0 &&& mask26; let h1 := h1 + c0

  rawStoreU64 out        h0
  rawStoreU64 (out + 8)  h1
  rawStoreU64 (out + 16) h2
  rawStoreU64 (out + 24) h3
  rawStoreU64 (out + 32) h4
  rawStoreU64 (out + 40) h5
  rawStoreU64 (out + 48) h6
  rawStoreU64 (out + 56) h7
  rawStoreU64 (out + 64) h8
  rawStoreU64 (out + 72) h9

/-- `out = a^2 mod p` (10-limb `ref10` `UInt64` squaring). `out` may alias `a`. -/
@[noinline] def feSq (out a : Ptr) : SolanaM Unit := do
  let f0 ← rawLoadU64 a;        let f1 ← rawLoadU64 (a + 8);  let f2 ← rawLoadU64 (a + 16); let f3 ← rawLoadU64 (a + 24); let f4 ← rawLoadU64 (a + 32)
  let f5 ← rawLoadU64 (a + 40); let f6 ← rawLoadU64 (a + 48); let f7 ← rawLoadU64 (a + 56); let f8 ← rawLoadU64 (a + 64); let f9 ← rawLoadU64 (a + 72)
  let f0_2 := f0 * 2; let f1_2 := f1 * 2; let f2_2 := f2 * 2; let f3_2 := f3 * 2; let f4_2 := f4 * 2
  let f5_2 := f5 * 2; let f6_2 := f6 * 2; let f7_2 := f7 * 2
  let f5_38 := f5 * 38; let f6_38 := f6 * 38; let f7_38 := f7 * 38; let f8_38 := f8 * 38; let f9_38 := f9 * 38
  let f5_19 := f5 * 19; let f6_19 := f6 * 19; let f7_19 := f7 * 19; let f8_19 := f8 * 19; let f9_19 := f9 * 19

  let h0 := f0*f0   + f1_2*f9_38 + f2_2*f8_19 + f3_2*f7_38 + f4_2*f6_19 + f5_2*f5_19
  let h1 := f0_2*f1 + f2*f9_38   + f3_2*f8_19 + f4*f7_38   + f5_2*f6_19
  let h2 := f0_2*f2 + f1_2*f1    + f3_2*f9_38 + f4_2*f8_19 + f5_2*f7_38 + f6*f6_19
  let h3 := f0_2*f3 + f1_2*f2    + f4*f9_38   + f5_2*f8_19 + f6*f7_38
  let h4 := f0_2*f4 + f1_2*f3_2  + f2*f2      + f5_2*f9_38 + f6_2*f8_19 + f7_2*f7_19
  let h5 := f0_2*f5 + f1_2*f4    + f2_2*f3    + f6*f9_38   + f7_2*f8_19
  let h6 := f0_2*f6 + f1_2*f5_2  + f2_2*f4    + f3_2*f3    + f7_2*f9_38 + f8*f8_19
  let h7 := f0_2*f7 + f1_2*f6    + f2_2*f5    + f3_2*f4    + f8*f9_38
  let h8 := f0_2*f8 + f1_2*f7_2  + f2_2*f6    + f3_2*f5_2  + f4*f4      + f9*f9_38
  let h9 := f0_2*f9 + f1_2*f8    + f2_2*f7    + f3_2*f6    + f4_2*f5

  let c0 := h0 >>> 26; let h0 := h0 &&& mask26; let h1 := h1 + c0
  let c4 := h4 >>> 26; let h4 := h4 &&& mask26; let h5 := h5 + c4
  let c1 := h1 >>> 25; let h1 := h1 &&& mask25; let h2 := h2 + c1
  let c5 := h5 >>> 25; let h5 := h5 &&& mask25; let h6 := h6 + c5
  let c2 := h2 >>> 26; let h2 := h2 &&& mask26; let h3 := h3 + c2
  let c6 := h6 >>> 26; let h6 := h6 &&& mask26; let h7 := h7 + c6
  let c3 := h3 >>> 25; let h3 := h3 &&& mask25; let h4 := h4 + c3
  let c7 := h7 >>> 25; let h7 := h7 &&& mask25; let h8 := h8 + c7
  let c4 := h4 >>> 26; let h4 := h4 &&& mask26; let h5 := h5 + c4
  let c8 := h8 >>> 26; let h8 := h8 &&& mask26; let h9 := h9 + c8
  let c9 := h9 >>> 25; let h9 := h9 &&& mask25; let h0 := h0 + c9 * 19
  let c0 := h0 >>> 26; let h0 := h0 &&& mask26; let h1 := h1 + c0

  rawStoreU64 out        h0
  rawStoreU64 (out + 8)  h1
  rawStoreU64 (out + 16) h2
  rawStoreU64 (out + 24) h3
  rawStoreU64 (out + 32) h4
  rawStoreU64 (out + 40) h5
  rawStoreU64 (out + 48) h6
  rawStoreU64 (out + 56) h7
  rawStoreU64 (out + 64) h8
  rawStoreU64 (out + 72) h9

private def feSqRepeatLoop (out : Ptr) (rem : UInt64) : SolanaM Unit := do
  if h : rem == 0 then return ()
  else
    feSq out out
    feSqRepeatLoop out (rem - 1)
termination_by rem.toNat
decreasing_by
  have hne : rem ≠ 0 := by intro h0; simp [h0] at h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < rem.toNat := by
    have hnz : rem.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (rem - 1).toNat < rem.toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
  omega

/-- `out = a^(2^n) mod p` (`n ≥ 1`). `out` must not alias `a`. -/
@[noinline] private def feSqRepeat (out a : Ptr) (n : UInt64) : SolanaM Unit := do
  feSq out a
  feSqRepeatLoop out (n - 1)

/-- Compute `out = z^((p - 5) / 8) = z^(2^252 - 3) mod p`. -/
@[noinline] def fePowP58 (out z : Ptr) : SolanaM Unit := do
  let buf ← rawStackAlloc 320
  let t0 := buf
  let t1 := buf + 80
  let t2 := buf + 160
  let t3 := buf + 240
  feSq t0 z
  feSqRepeat t1 t0 2
  feMul t1 z t1
  feMul t2 t0 t1
  feSq t0 t2
  feMul t0 t1 t0
  feSqRepeat t1 t0 5
  feMul t1 t1 t0
  feSqRepeat t2 t1 10
  feMul t2 t2 t1
  feSqRepeat t3 t2 20
  feMul t3 t3 t2
  feSqRepeat t2 t3 10
  feMul t2 t2 t1
  feSqRepeat t3 t2 50
  feMul t3 t3 t2
  feSqRepeat t1 t3 100
  feMul t1 t1 t3
  feSqRepeat t3 t1 50
  feMul t3 t3 t2
  feSqRepeat out t3 2
  feMul out out z

/-- Check canonical equality of two reduced 10-limb field elements. -/
@[inline] def feEq (a b : Ptr) : SolanaM Bool := do
  let e0 := (← rawLoadU64 a)        == (← rawLoadU64 b)
  let e1 := (← rawLoadU64 (a + 8))  == (← rawLoadU64 (b + 8))
  let e2 := (← rawLoadU64 (a + 16)) == (← rawLoadU64 (b + 16))
  let e3 := (← rawLoadU64 (a + 24)) == (← rawLoadU64 (b + 24))
  let e4 := (← rawLoadU64 (a + 32)) == (← rawLoadU64 (b + 32))
  let e5 := (← rawLoadU64 (a + 40)) == (← rawLoadU64 (b + 40))
  let e6 := (← rawLoadU64 (a + 48)) == (← rawLoadU64 (b + 48))
  let e7 := (← rawLoadU64 (a + 56)) == (← rawLoadU64 (b + 56))
  let e8 := (← rawLoadU64 (a + 64)) == (← rawLoadU64 (b + 64))
  let e9 := (← rawLoadU64 (a + 72)) == (← rawLoadU64 (b + 72))
  return e0 && e1 && e2 && e3 && e4 && e5 && e6 && e7 && e8 && e9

/-- Returns `true` iff the 32-byte compressed Edwards-y point at `pkPtr` is on Curve25519. -/
@[noinline] def ed25519IsOnCurvePtr (pkPtr : Ptr) : SolanaM Bool := do
  let buf ← rawStackAlloc 720
  let y   := buf
  let y2  := buf + 80
  let u   := buf + 160
  let v   := buf + 240
  let d   := buf + 320
  let one := buf + 400
  let uv3 := buf + 480
  let uv7 := buf + 560
  let x   := buf + 640

  -- one = 1
  rawStoreU64 one 1; rawStoreU64 (one + 8) 0; rawStoreU64 (one + 16) 0; rawStoreU64 (one + 24) 0; rawStoreU64 (one + 32) 0
  rawStoreU64 (one + 40) 0; rawStoreU64 (one + 48) 0; rawStoreU64 (one + 56) 0; rawStoreU64 (one + 64) 0; rawStoreU64 (one + 72) 0
  -- d = -121665 / 121666 mod p (10-limb ref10)
  rawStoreU64 d        0x035978a3
  rawStoreU64 (d + 8)  0x00d37284
  rawStoreU64 (d + 16) 0x03156ebd
  rawStoreU64 (d + 24) 0x006a0a0e
  rawStoreU64 (d + 32) 0x0001c029
  rawStoreU64 (d + 40) 0x0179e898
  rawStoreU64 (d + 48) 0x03a03cbb
  rawStoreU64 (d + 56) 0x01ce7198
  rawStoreU64 (d + 64) 0x02e2b6ff
  rawStoreU64 (d + 72) 0x01480db3

  feFromBytes y pkPtr
  feSq y2 y
  feSub u y2 one
  feMul v d y2
  feAdd v v one

  feSq x v
  feMul uv3 x v
  feMul uv3 u uv3
  feSq uv7 x
  feMul uv7 uv3 uv7

  fePowP58 x uv7
  feMul x uv3 x

  feSq uv7 x
  feMul uv7 v uv7
  feReduce uv7
  feReduce u
  let eqPos ← feEq uv7 u
  if eqPos then return true
  let zero := d
  rawStoreU64 zero 0; rawStoreU64 (zero + 8) 0; rawStoreU64 (zero + 16) 0; rawStoreU64 (zero + 24) 0; rawStoreU64 (zero + 32) 0
  rawStoreU64 (zero + 40) 0; rawStoreU64 (zero + 48) 0; rawStoreU64 (zero + 56) 0; rawStoreU64 (zero + 64) 0; rawStoreU64 (zero + 72) 0
  feSub uv3 zero u
  feReduce uv3
  feEq uv7 uv3

end LeanMultisig.Wire.Curve25519
