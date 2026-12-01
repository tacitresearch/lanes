/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics
import Lanes.Lib.Compress.Sound
import Lanes.Lib.Encoding.CsvSound
import Lanes.Lib.Encoding.DerSound
import Lanes.Lib.Encoding.Base32
import Lanes.Lib.Encoding.Utf16
import Lanes.Lib.Encoding.Varint
import Lanes.Lib.Encoding.Protobuf
import Lanes.Lib.Otlp.Batch
import Lanes.Lib.Encoding.QuotedPrintableSound
import Lanes.Lib.Encoding.FloatSound
import Lanes.Lib.PathSound
import Lanes.Lib.Encoding.Cbor
import Lanes.Lib.Encoding.Cbor.Sound
import Lanes.Lib.Mail.Sound
import Lanes.Lib.Unicode.GeneralCategory
import Lanes.Lib.Unicode.Normalize
import Lanes.Lib.Unicode.Precis
import Lanes.Lib.Unicode.NormalizeSound
import Lanes.Lib.Crypto.Aead
import Lanes.Lib.Crypto.Hkdf

/-! The axiom gate (rule 5.5, see `Tests/Axioms.lean`) for the theorems of `Lanes/Lib/`. -/

-- Lanes.Lib.Compress.Sound
/-- info: 'Lanes.Inflate.size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Inflate.size_le

/-- info: 'Lanes.Gzip.size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Gzip.size_le

/-- info: 'Lanes.Zlib.size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Zlib.size_le

/-- info: 'Lanes.Inflate.symbols_refuses_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Inflate.symbols_refuses_literal

/-- info: 'Lanes.Inflate.inflateFrom_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Inflate.inflateFrom_stored

-- Lanes.Lib.Encoding.FloatSound
/-- info: 'Lanes.Binary64.nearest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Binary64.nearest_iff

/-- info: 'Lanes.Binary64.ofDecimal_shortest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Binary64.ofDecimal_shortest

/-- info: 'Lanes.Binary64.shortest_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Binary64.shortest_minimal

/-- info: 'Lanes.Binary64.shortest_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Binary64.shortest_nearest

/-- info: 'Lanes.Binary64.parse_format' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Binary64.parse_format

/-- info: 'Lanes.Binary64.ofDecimal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Binary64.ofDecimal_iff

/-- info: 'Lanes.Binary64.parse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Binary64.parse_iff

/-- info: 'Lanes.Binary64.parse_format_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Binary64.parse_format_nan

-- Lanes.Lib.Encoding.DerSound
/-- info: 'Lanes.Der.read?_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Der.read?_eq_some_iff

/-- info: 'Lanes.Der.read?_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Der.read?_encode

/-- info: 'Lanes.Der.int?_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Der.int?_eq_some_iff

/-- info: 'Lanes.Der.bits?_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Der.bits?_eq_some_iff

/-- info: 'Lanes.Der.oid?_oid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Der.oid?_oid

/-- info: 'Lanes.Der.oid_of_oid?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Der.oid_of_oid?

/-- info: 'Lanes.Der.utcTime?_utcTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Der.utcTime?_utcTime

/-- info: 'Lanes.Der.utcTime_of_utcTime?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Der.utcTime_of_utcTime?

/-- info: 'Lanes.Der.generalizedTime?_generalizedTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Der.generalizedTime?_generalizedTime

/-- info: 'Lanes.Der.generalizedTime_of_generalizedTime?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Der.generalizedTime_of_generalizedTime?

/-- info: 'Lanes.Der.octets?_eq_some_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Der.octets?_eq_some_iff

/-- info: 'Lanes.Der.sequence?_eq_some_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Der.sequence?_eq_some_iff

/-- info: 'Lanes.Der.bool?_eq_some_iff' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Der.bool?_eq_some_iff

-- Lanes.Lib.Encoding.Pem
/-- info: 'Lanes.Pem.decode_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Pem.decode_write

-- Lanes.Lib.Encoding.QuotedPrintableSound
/-- info: 'Lanes.QuotedPrintable.decode_quotedPrintable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.QuotedPrintable.decode_quotedPrintable

-- Lanes.Lib.Encoding.Utf16
/-- info: 'Lanes.Utf16.decode_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Utf16.decode_eq_some_iff

/-- info: 'Lanes.Utf16.length_eq_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Utf16.length_eq_size

-- Lanes.Lib.Encoding.Protobuf
/-- info: 'Lanes.Protobuf.read_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Protobuf.read_encode

-- Lanes.Lib.Encoding.Varint
/-- info: 'Lanes.Varint.readU_encodeU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Varint.readU_encodeU

/-- info: 'Lanes.Varint.readS_encodeS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Varint.readS_encodeS

-- Lanes.Lib.Mail.Message
/-- info: 'Lanes.Mail.Message.wellformed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Message.wellformed

/-- info: 'Lanes.Mail.Message.header_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Message.header_fields

/-- info: 'Lanes.Mail.Message.header_ne_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Message.header_ne_nil

-- Lanes.Lib.Mail.Smtp
/-- info: 'Lanes.Smtp.Conn.step_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Smtp.Conn.step_secret

/-- info: 'Lanes.Smtp.Conn.step_private' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Smtp.Conn.step_private

/-- info: 'Lanes.Smtp.Conn.start_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Smtp.Conn.start_inv

/-- info: 'Lanes.Smtp.Conn.step_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Smtp.Conn.step_inv

/-- info: 'Lanes.Smtp.Conn.step_uncertain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Smtp.Conn.step_uncertain

/-- info: 'Lanes.Smtp.Conn.step_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Smtp.Conn.step_sent

/-- info: 'Lanes.Smtp.Conn.step_failed_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Smtp.Conn.step_failed_content

/-- info: 'Lanes.Smtp.Conn.step_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Smtp.Conn.step_content

/-- info: 'Lanes.Smtp.dataLines_stuff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Smtp.dataLines_stuff

-- Lanes.Lib.Crypto.Aead
/-- info: 'Lanes.Aead.decrypt_encrypt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Aead.decrypt_encrypt

/-- info: 'Lanes.Aead.size_encrypt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Aead.size_encrypt

-- Lanes.Lib.Crypto.Hkdf
/-- info: 'Lanes.Hkdf.size_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Hkdf.size_expand

-- Lanes.Lib.Crypto.Hmac
/-- info: 'Lanes.Bytes.unhex?_hex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Bytes.unhex?_hex

-- Lanes.Lib.Crypto.Native
/-- info: 'Lanes.Bytes.same_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Bytes.same_iff

-- Lanes.Lib.Crypto.PublicKey
/-- info: 'Lanes.Bytes.size_ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Bytes.size_ofNat

/-- info: 'Lanes.Rsa.powMod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Rsa.powMod_eq

/-- info: 'Lanes.PublicKey.ofSpki?_spki' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.PublicKey.ofSpki?_spki

-- Lanes.Lib.Encoding.Base32
/-- info: 'Lanes.Base32.decode_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Base32.decode_eq_some_iff

/-- info: 'Lanes.Base32.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Base32.decode_encode

/-- info: 'Lanes.Base32.length_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Base32.length_encode

/-- info: 'Lanes.Base32.encodeList_eq_encodeListTR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Base32.encodeList_eq_encodeListTR

/-- info: 'Lanes.Base32.decodeList_eq_decodeListTR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Base32.decodeList_eq_decodeListTR

-- Lanes.Lib.Encoding.Base64
/-- info: 'Lanes.Base64.decode_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Base64.decode_eq_some_iff

/-- info: 'Lanes.Base64.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Base64.decode_encode

/-- info: 'Lanes.Base64.allowed_of_mem_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Base64.allowed_of_mem_encode

/-- info: 'Lanes.Base64.length_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Base64.length_encode

/-- info: 'Lanes.Base64.encodeList_eq_encodeListTR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Base64.encodeList_eq_encodeListTR

/-- info: 'Lanes.Base64.decodeList_eq_decodeListTR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Base64.decodeList_eq_decodeListTR

/-- info: 'Lanes.Base64.decode_eq_none_of_not_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Base64.decode_eq_none_of_not_allowed

/-- info: 'Lanes.Base64.decode_eq_none_of_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Base64.decode_eq_none_of_length

-- Lanes.Lib.Encoding.Cbor.Classes
/-- info: 'Lanes.Cbor.nat?_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cbor.nat?_ofNat

/-- info: 'Lanes.Cbor.int?_ofInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cbor.int?_ofInt

-- Lanes.Lib.Encoding.Cbor.Derive
/-- info: 'Lanes.Cbor.Fields.readObject_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cbor.Fields.readObject_object

/-- info: 'Lanes.Cbor.Codec.ofAlts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cbor.Codec.ofAlts

-- Lanes.Lib.Encoding.Cbor.Sound
/-- info: 'Lanes.Cbor.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cbor.decode_encode

/-- info: 'Lanes.Cbor.decode_encodeDeterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cbor.decode_encodeDeterministic

/-- info: 'Lanes.Cbor.encodeDeterministic_eq_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cbor.encodeDeterministic_eq_of_equiv

/-- info: 'Lanes.Cbor.eq_of_decode_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cbor.eq_of_decode_strict

/-- info: 'Lanes.Cbor.fits_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cbor.fits_of_decode

/-- info: 'Lanes.Cbor.decode_tooLarge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cbor.decode_tooLarge

/-- info: 'Lanes.Cbor.size_of_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Cbor.size_of_decode

-- Lanes.Lib.Encoding.CsvSound
/-- info: 'Lanes.Csv.parse_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Csv.parse_write

-- Lanes.Lib.Encoding.Digits
/-- info: 'Lanes.Digits.ofChars?_toChars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Digits.ofChars?_toChars

/-- info: 'Lanes.Digits.ofChars?_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Digits.ofChars?_fixed

/-- info: 'Lanes.Digits.head_toChars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Digits.head_toChars

/-- info: 'Lanes.Digits.join_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Digits.join_split

-- Lanes.Lib.Encoding.Json.BasicSound
/-- info: 'Lanes.Json.isNull_iff' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Json.isNull_iff

/-- info: 'Lanes.Json.getBool?_eq_ok' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Json.getBool?_eq_ok

/-- info: 'Lanes.Json.getStr?_eq_ok' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Json.getStr?_eq_ok

/-- info: 'Lanes.Json.getNum?_eq_ok' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Json.getNum?_eq_ok

/-- info: 'Lanes.Json.getArr?_eq_ok' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Json.getArr?_eq_ok

/-- info: 'Lanes.Json.getObj?_eq_ok' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Json.getObj?_eq_ok

/-- info: 'Lanes.Json.getInt?_eq_ok' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Json.getInt?_eq_ok

/-- info: 'Lanes.Json.getNat?_eq_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.getNat?_eq_ok

/-- info: 'Lanes.Json.getArrVal?_eq_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.getArrVal?_eq_ok

/-- info: 'Lanes.Json.getObjVal?_eq_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.getObjVal?_eq_ok

/-- info: 'Lanes.Json.getObjVal?_mkObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.getObjVal?_mkObj

-- Lanes.Lib.Encoding.Json.Classes
/-- info: 'Lanes.fromJson?_toJson_json' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_json

/-- info: 'Lanes.fromJson?_toJson_jsonNumber' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_jsonNumber

/-- info: 'Lanes.fromJson?_toJson_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_unit

/-- info: 'Lanes.fromJson?_toJson_bool' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_bool

/-- info: 'Lanes.fromJson?_toJson_nat' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_nat

/-- info: 'Lanes.fromJson?_toJson_int' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_int

/-- info: 'Lanes.fromJson?_toJson_string' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_string

/-- info: 'Lanes.fromJson?_toJson_fin' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_fin

/-- info: 'Lanes.fromJson?_toJson_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_array

/-- info: 'Lanes.fromJson?_toJson_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_list

/-- info: 'Lanes.fromJson?_toJson_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_prod

/-- info: 'Lanes.fromJson?_toJson_none' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_none

/-- info: 'Lanes.fromJson?_toJson_some' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_some

/-- info: 'Lanes.fromJson?_toJson_int64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_int64

/-- info: 'Lanes.fromJson?_toJson_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_subtype

/-- info: 'Lanes.fromJson?_toJson_option' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.fromJson?_toJson_option

-- Lanes.Lib.Encoding.Json.Derive
/-- info: 'Lanes.Json.Fields.readObject_object' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.Fields.readObject_object

/-- info: 'Lanes.Json.Codec.ofAlts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.Codec.ofAlts

-- Lanes.Lib.Encoding.Json.ParserSound
/-- info: 'Lanes.Json.Parser.rest_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.Parser.rest_next

/-- info: 'Lanes.Json.Parser.rest_eq_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.Parser.rest_eq_nil

/-- info: 'Lanes.Json.parse_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.parse_complete

/-- info: 'Lanes.Json.parse_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.parse_sound

/-- info: 'Lanes.Json.parse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.parse_iff

/-- info: 'Lanes.Json.parse_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.parse_compress

/-- info: 'Lanes.Json.parse_pretty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.parse_pretty

-- Lanes.Lib.Encoding.Json.PrinterSound
/-- info: 'Lanes.Json.text_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.text_compress

/-- info: 'Lanes.Json.text_pretty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.text_pretty

/-- info: 'Lanes.Json.fromUTF8?_compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.fromUTF8?_compress

/-- info: 'Lanes.Json.fromUTF8?_pretty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.fromUTF8?_pretty

/-- info: 'Lanes.Json.number_toString' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.number_toString

/-- info: 'Lanes.Json.ofScientific_mantissa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.ofScientific_mantissa

/-- info: 'Lanes.Json.compress_printable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Json.compress_printable

-- Lanes.Lib.LogSound
/-- info: 'Lanes.Log.render_printable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Log.render_printable

/-- info: 'Lanes.Log.render_oneLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Log.render_oneLine

/-- info: 'Lanes.Log.parse_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Log.parse_render

-- Lanes.Lib.Trace.Context
/-- info: 'Lanes.Trace.Parent.parse?_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Trace.Parent.parse?_render

/-- info: 'Lanes.Trace.State.parse?_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Trace.State.parse?_render

/-- info: 'Lanes.Trace.State.parse_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Trace.State.parse_render

-- Lanes.Lib.Otlp.Batch
/-- info: 'Lanes.Otlp.Batch.step_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Otlp.Batch.step_bounded

/-- info: 'Lanes.Otlp.Batch.step_send' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Otlp.Batch.step_send

/-- info: 'Lanes.Otlp.Batch.step_counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Otlp.Batch.step_counted

/-- info: 'Lanes.Otlp.Batch.step_add_room' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Otlp.Batch.step_add_room

/-- info: 'Lanes.Otlp.Batch.step_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Otlp.Batch.step_ok

/-- info: 'Lanes.Otlp.Batch.step_answered_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Otlp.Batch.step_answered_other

-- Lanes.Lib.Otlp.Trace
/-- info: 'Lanes.Otlp.Span.length_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Otlp.Span.length_bounded

/-- info: 'Lanes.Otlp.Span.name_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Otlp.Span.name_bounded

-- Lanes.Lib.Otlp.Metrics
/-- info: 'Lanes.Otlp.runningSums_ofHistogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Otlp.runningSums_ofHistogram

/-- info: 'Lanes.Otlp.ofFamily_histogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Otlp.ofFamily_histogram

-- Lanes.Lib.Metrics
/-- info: 'Lanes.Metrics.Histogram.observeAll_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Metrics.Histogram.observeAll_eq

/-- info: 'Lanes.Metrics.Histogram.buckets_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Metrics.Histogram.buckets_pairwise

/-- info: 'Lanes.Metrics.Histogram.buckets_getLast' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Metrics.Histogram.buckets_getLast

/-- info: 'Lanes.Metrics.readLabelValue_escapeLabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Metrics.readLabelValue_escapeLabel

/-- info: 'Lanes.Metrics.readHelp_escapeHelp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Metrics.readHelp_escapeHelp

/-- info: 'Lanes.Metrics.newline_not_mem_escapeLabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Metrics.newline_not_mem_escapeLabel

/-- info: 'Lanes.Metrics.newline_not_mem_escapeHelp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Metrics.newline_not_mem_escapeHelp

/-- info: 'Lanes.Metrics.valid_sanitize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Metrics.valid_sanitize

/-- info: 'Lanes.Metrics.sanitize_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Metrics.sanitize_of_valid

-- Lanes.Lib.PathSound
/-- info: 'Lanes.Path.clean_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Path.clean_clean

/-- info: 'Lanes.Path.under_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Path.under_names

-- Lanes.Lib.Net.Deadline
/-- info: 'Lanes.Deadline.Watch.start_due' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Deadline.Watch.start_due

/-- info: 'Lanes.Deadline.Watch.start_watcher' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Deadline.Watch.start_watcher

/-- info: 'Lanes.Deadline.Watch.start_late' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Deadline.Watch.start_late

/-- info: 'Lanes.Deadline.Watch.start_watched' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Deadline.Watch.start_watched

/-- info: 'Lanes.Deadline.Watch.finish_watched' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Deadline.Watch.finish_watched

/-- info: 'Lanes.Deadline.Watch.wake_watched' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.Deadline.Watch.wake_watched

/-- info: 'Lanes.Deadline.Watch.wake_sleep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Deadline.Watch.wake_sleep

/-- info: 'Lanes.Deadline.Watch.wake_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Deadline.Watch.wake_close

/-- info: 'Lanes.Deadline.Watch.wake_leave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Deadline.Watch.wake_leave

-- Lanes.Lib.Net.Ip
/-- info: 'Lanes.Ip.parse_print' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Ip.parse_print

/-- info: 'Lanes.Ip.longestZeroRun_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Ip.longestZeroRun_some

/-- info: 'Lanes.Ip.longestZeroRun_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Ip.longestZeroRun_none

/-- info: 'Lanes.Ip.Prefix.parse_print' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Ip.Prefix.parse_print

/-- info: 'Lanes.Ip.Prefix.contains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Ip.Prefix.contains_iff

/-- info: 'Lanes.Ip.isLoopback_v4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Ip.isLoopback_v4

/-- info: 'Lanes.Ip.isLoopback_v6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Ip.isLoopback_v6

/-- info: 'Lanes.Ip.Prefix.masked_masked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Ip.Prefix.masked_masked

/-- info: 'Lanes.Ip.Prefix.contains_masked' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Ip.Prefix.contains_masked

-- Lanes.Lib.Net.Percent
/-- info: 'Lanes.Http.percentDecode_percentEncode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.percentDecode_percentEncode

/-- info: 'Lanes.Http.percentEncode_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.percentEncode_plain

-- Lanes.Lib.Net.ChannelSound
/-- info: 'Lanes.Channel.Reading.sound_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Channel.Reading.sound_run

/-- info: 'Lanes.Channel.Ending.sound_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Channel.Ending.sound_run

/-- info: 'Lanes.Channel.settle_ready' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Channel.settle_ready

/-- info: 'Lanes.Channel.settle_farewell' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Channel.settle_farewell

/-- info: 'Lanes.Channel.settle_clear' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Channel.settle_clear

/-- info: 'Lanes.Channel.drained_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Channel.drained_iff

/-- info: 'Lanes.Channel.next_give' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Channel.next_give

/-- info: 'Lanes.Channel.next_failed' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Channel.next_failed

/-- info: 'Lanes.Channel.next_socket' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Channel.next_socket

/-- info: 'Lanes.Channel.of_empty' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Channel.of_empty

-- Lanes.Lib.Net.DialSound
/-- info: 'Lanes.Dial.resolved_found' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Dial.resolved_found

/-- info: 'Lanes.Dial.resolved_none' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Dial.resolved_none

/-- info: 'Lanes.Dial.Lookups.latest_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Dial.Lookups.latest_run

/-- info: 'Lanes.Dial.route_shaking' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Dial.route_shaking

/-- info: 'Lanes.Dial.shaken_up' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Dial.shaken_up

/-- info: 'Lanes.Dial.Dialing.sound_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Dial.Dialing.sound_run

-- Lanes.Lib.Net.UrlSound
/-- info: 'Lanes.Url.parse_print' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Url.parse_print

/-- info: 'Lanes.Url.parse_print_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Url.parse_print_of_valid

/-- info: 'Lanes.Url.dotFree_removeDots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Url.dotFree_removeDots

/-- info: 'Lanes.Url.removeDots_of_dotFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Url.removeDots_of_dotFree

/-- info: 'Lanes.Url.removeDots_removeDots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Url.removeDots_removeDots

/-- info: 'Lanes.Url.resolve_of_scheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Url.resolve_of_scheme

/-- info: 'Lanes.Url.resolve_of_absolute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Url.resolve_of_absolute

/-- info: 'Lanes.Url.dotFree_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Url.dotFree_resolve

/-- info: 'Lanes.Url.normalize_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Url.normalize_normalize

-- Lanes.Lib.Pool
/-- info: 'Lanes.Pool.run_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Pool.run_out

/-- info: 'Lanes.Pool.run_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Pool.run_size

/-- info: 'Lanes.Pool.run_waiting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Pool.run_waiting

/-- info: 'Lanes.Pool.never_again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Pool.never_again

-- Lanes.Lib.RateLimit
/-- info: 'Lanes.RateLimit.credit_allow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.RateLimit.credit_allow_le

/-- info: 'Lanes.RateLimit.credit_reserve_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.RateLimit.credit_reserve_le

/-- info: 'Lanes.RateLimit.credit_allowAll_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.RateLimit.credit_allowAll_le

/-- info: 'Lanes.RateLimit.allowed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.RateLimit.allowed_le

/-- info: 'Lanes.RateLimit.allow_after_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.RateLimit.allow_after_reserve

-- Lanes.Lib.RateLimit.Table
/-- info: 'Lanes.RateLimit.Table.size_allow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.RateLimit.Table.size_allow_le

/-- info: 'Lanes.RateLimit.Table.allowed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.RateLimit.Table.allowed_le

-- Lanes.Lib.Time.Civil
/-- info: 'Lanes.Civil.ofDays_toDays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Civil.ofDays_toDays

/-- info: 'Lanes.Civil.toDays_ofDays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Civil.toDays_ofDays

/-- info: 'Lanes.Civil.ofUnix_toUnix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Civil.ofUnix_toUnix

/-- info: 'Lanes.Civil.toUnix_ofUnix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Civil.toUnix_ofUnix

-- Lanes.Lib.Time.Format
/-- info: 'Lanes.TimeFormat.parseRfc3339_print' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.TimeFormat.parseRfc3339_print

/-- info: 'Lanes.TimeFormat.parseHttpDate_print' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.TimeFormat.parseHttpDate_print

-- Lanes.Lib.Mail.MessageSound
/-- info: 'Lanes.Mail.Message.lines_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Message.lines_fit

/-- info: 'Lanes.Mail.Message.header_bcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.Message.header_bcc

-- Lanes.Lib.Unicode.Runs
/-- info: 'Lanes.Unicode.RunTable.get_ofRuns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.RunTable.get_ofRuns

-- Lanes.Lib.Unicode.GeneralCategory
/-- info: 'Lanes.Unicode.generalCategoryOf_eq_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.generalCategoryOf_eq_runs

-- Lanes.Lib.Unicode.Normalize
/-- info: 'Lanes.Unicode.nfc_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.nfc_of_lt

/-- info: 'Lanes.Unicode.nfd_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.nfd_of_lt

/-- info: 'Lanes.Unicode.nfcWithin_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.nfcWithin_eq_none_iff

/-- info: 'Lanes.Unicode.nfdWithin_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.nfdWithin_eq_none_iff

/-- info: 'Lanes.Unicode.nfcWithin_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.nfcWithin_eq_some_iff

/-- info: 'Lanes.Unicode.nfdWithin_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.nfdWithin_eq_some_iff

-- Lanes.Lib.Unicode.BidiClass
/-- info: 'Lanes.Unicode.bidiClassOf_eq_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.bidiClassOf_eq_runs

-- Lanes.Lib.Unicode.Marks
/-- info: 'Lanes.Unicode.marks_eq_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.marks_eq_runs

-- Lanes.Lib.Unicode.Precis
/-- info: 'Lanes.Unicode.Precis.Profile.enforce_conforms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.Precis.Profile.enforce_conforms

/-- info: 'Lanes.Unicode.Precis.Profile.enforce_of_conforms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.Precis.Profile.enforce_of_conforms

/-- info: 'Lanes.Unicode.Precis.Profile.enforce_enforce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.Precis.Profile.enforce_enforce

/-- info: 'Lanes.Unicode.Precis.Profile.settle_of_enforce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.Precis.Profile.settle_of_enforce

/-- info: 'Lanes.Unicode.Precis.Profile.equivalent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.Precis.Profile.equivalent_iff

-- Lanes.Lib.Unicode.NormalizeSound
/-- info: 'Lanes.Unicode.nfc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.nfc_eq

/-- info: 'Lanes.Unicode.nfd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.nfd_eq

/-- info: 'Lanes.Unicode.nfd_nfd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.nfd_nfd

/-- info: 'Lanes.Unicode.nfc_nfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.nfc_nfc

/-- info: 'Lanes.Unicode.nfd_nfc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.nfd_nfc

/-- info: 'Lanes.Unicode.nfc_nfd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Unicode.nfc_nfd

-- Lanes.Lib.Mail.AddressSound
/-- info: 'Lanes.Mail.NameAddr.read?_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.NameAddr.read?_iff

/-- info: 'Lanes.Mail.NameAddr.readList?_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.NameAddr.readList?_iff

/-- info: 'Lanes.Mail.NameAddr.read?_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.NameAddr.read?_clean

/-- info: 'Lanes.Mail.NameAddr.readList?_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.NameAddr.readList?_clean

/-- info: 'Lanes.Mail.NameAddr.address?_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.NameAddr.address?_reads

/-- info: 'Lanes.Mail.NameAddr.read?_address?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.NameAddr.read?_address?

/-- info: 'Lanes.Mail.NameAddr.readList?_address?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Mail.NameAddr.readList?_address?
