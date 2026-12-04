import Lean.Elab.Term

namespace Intval2Lean.CenterRadius
open Lean Elab Term

private def validDigits (data : ByteArray) : Bool := Id.run do
  for c in data do
    unless (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102) do return false
  return true

/-- Embed a payload as an ordinary kernel string literal. Check the transport
format here so a truncated sidecar cannot silently denote extra zero entries. -/
elab "hex_payload% " bytes:num s:term : term => do
  let e ← elabTermEnsuringType s (mkConst ``String)
  let .lit (.strVal data) := e | throwErrorAt s "expected a hexadecimal string literal"
  unless data.utf8ByteSize == bytes.getNat do
    throwErrorAt s "wrong hexadecimal payload length: expected {bytes.getNat} bytes, got {data.utf8ByteSize}"
  unless validDigits data.toUTF8 do throwErrorAt s "expected lowercase hexadecimal digits"
  return e

/-- All ASCII bytes, including zero, are digits of base 128. Character and byte
length agree exactly for ASCII strings. -/
elab "ascii_payload% " bytes:num s:term : term => do
  let e ← elabTermEnsuringType s (mkConst ``String)
  let .lit (.strVal data) := e | throwErrorAt s "expected an ASCII payload literal"
  unless data.utf8ByteSize == bytes.getNat && data.length == bytes.getNat do
    throwErrorAt s "expected exactly {bytes.getNat} base-128 digits"
  return e

end Intval2Lean.CenterRadius
