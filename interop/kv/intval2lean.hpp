// Write finite kv::interval<double> endpoints to an Intval2Lean TOML claim.
#pragma once

#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <ostream>
#include <stdexcept>
#include <kv/interval.hpp>

namespace intval2lean {

inline void write_endpoint(std::ostream& out, double value) {
    static_assert(std::numeric_limits<double>::is_iec559 &&
                  sizeof(double) == sizeof(std::uint64_t), "binary64 double required");
    if (!std::isfinite(value))
        throw std::invalid_argument("Intval2Lean requires finite endpoints");

    std::uint64_t bits;
    std::memcpy(&bits, &value, sizeof(bits));
    constexpr char digits[] = "0123456789abcdef";
    char hex[16];
    for (int i = 15; i >= 0; --i) {
        hex[i] = digits[bits & 15];
        bits >>= 4;
    }
    out << "\"f64:";
    out.write(hex, sizeof(hex));
    out << '"';
}

inline void write_box(std::ostream& out, const kv::interval<double>& x) {
    if (!(x.lower() <= x.upper()))
        throw std::invalid_argument("invalid interval endpoints");
    out << '[';
    write_endpoint(out, x.lower());
    out << ", ";
    write_endpoint(out, x.upper());
    out << ']';
}

// Write a dense table body. entry(i,j) uses zero-based row and column indices.
template <class Entry>
void write_dense(std::ostream& out, std::size_t rows, std::size_t cols, Entry entry) {
    if (!rows || !cols)
        throw std::invalid_argument("expected a nonempty matrix");
    out << "format = \"dense\"\nvalues = [\n";
    for (std::size_t i = 0; i < rows; ++i) {
        if (i) out << ",\n";
        out << "  [";
        for (std::size_t j = 0; j < cols; ++j) {
            if (j) out << ", ";
            write_box(out, entry(i, j));
        }
        out << ']';
    }
    out << "\n]\n";
}

} // namespace intval2lean
