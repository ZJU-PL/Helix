#pragma once

#include <stdexcept>
#include <string>

namespace smtinterpol {

class SMTLIBException : public std::runtime_error {
public:
    explicit SMTLIBException(const std::string& msg) : std::runtime_error(msg) {}
};

class UnsupportedOperationException : public std::runtime_error {
public:
    explicit UnsupportedOperationException(const std::string& msg) : std::runtime_error(msg) {}
};

class InternalError : public std::runtime_error {
public:
    explicit InternalError(const std::string& msg) : std::runtime_error(msg) {}
};

} // namespace smtinterpol
