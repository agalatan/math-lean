#pragma once
// Shared command-line and JSONL conventions for the two solvers (codex-8e3d, #837).
#include <charconv>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>

namespace solver_cli {

[[noreturn]] inline void bad_value(const std::string &option) {
  std::cerr << "input error: invalid value for " << option << "\n";
  std::exit(2);
}

inline int positive_int(const std::string &option, const std::string &s) {
  int value = 0;
  auto result = std::from_chars(s.data(), s.data() + s.size(), value);
  if (result.ec != std::errc{} || result.ptr != s.data() + s.size() || value <= 0) bad_value(option);
  return value;
}

inline double weight(const std::string &option, const std::string &s) {
  size_t end = 0;
  try {
    double value = std::stod(s, &end);
    if (end == s.size()) return value;
  } catch (const std::invalid_argument &) {
  } catch (const std::out_of_range &) {
  }
  bad_value(option);
}

inline std::string json_string(const std::string &name) {
  constexpr char hex[] = "0123456789abcdef";
  std::string s = "\"";
  for (unsigned char c : name) {
    if (c < 32) {
      s += "\\u00";
      s += hex[c >> 4];
      s += hex[c & 15];
    } else {
      if (c == '"' || c == '\\') s += '\\';
      s += char(c);
    }
  }
  return s + '"';
}

}  // namespace solver_cli
